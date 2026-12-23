use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const EXAMPLES: [&str; 7] = [
    "examples/kernel-allocator/src/lib.rs",
    "examples/capability-kernel/src/lib.rs",
    "examples/ziqa-kernel-patterns/src/lib.rs",
    "examples/mmio-driver/src/lib.rs",
    "examples/verified-page-table/src/lib.rs",
    "examples/verified-math/src/lib.rt",
    "examples/verified-ringbuf/src/lib.rs",
];

static NEXT_TEMP_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Self {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock is before the Unix epoch")
            .as_nanos();
        let serial = NEXT_TEMP_ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "rattlebridge-{label}-{}-{nonce}-{serial}",
            std::process::id()
        ));
        fs::create_dir_all(&path).expect("create unique test directory");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("rb-cli lives under crates/")
        .to_path_buf()
}

fn example(relative: &str) -> PathBuf {
    repo_root().join(relative)
}

fn rbridge<I, S>(args: I) -> Output
where
    I: IntoIterator<Item = S>,
    S: AsRef<OsStr>,
{
    Command::new(env!("CARGO_BIN_EXE_rbridge"))
        .args(args)
        .current_dir(repo_root())
        .output()
        .expect("invoke rbridge")
}

fn diagnostic(context: &str, output: &Output) -> String {
    format!(
        "{context}\nstatus: {}\n--- stdout ---\n{}\n--- stderr ---\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn assert_success(context: &str, output: &Output) {
    assert!(output.status.success(), "{}", diagnostic(context, output));
}

fn read_text(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|error| {
        panic!("failed to read {}: {error}", path.display());
    })
}

fn convert_zika(out_dir: &Path) -> Output {
    let input = example("examples/ziqa-kernel-patterns/src/lib.rs");
    rbridge([
        OsStr::new("convert"),
        input.as_os_str(),
        OsStr::new("--to"),
        OsStr::new("rattle"),
        OsStr::new("--dialect"),
        OsStr::new("plain"),
        OsStr::new("--lower-if-let"),
        OsStr::new("--monomorphize"),
        OsStr::new("--synth-contracts"),
        OsStr::new("--fold-consts"),
        OsStr::new("--out"),
        out_dir.as_os_str(),
    ])
}

fn collect_files(root: &Path) -> Vec<PathBuf> {
    fn visit(root: &Path, dir: &Path, files: &mut Vec<PathBuf>) {
        let mut entries: Vec<_> = fs::read_dir(dir)
            .unwrap_or_else(|error| {
                panic!("failed to walk {}: {error}", dir.display());
            })
            .map(|entry| entry.expect("read directory entry").path())
            .collect();
        entries.sort();
        for entry in entries {
            if entry.is_dir() {
                visit(root, &entry, files);
            } else {
                files.push(
                    entry
                        .strip_prefix(root)
                        .expect("walked file is under its root")
                        .to_path_buf(),
                );
            }
        }
    }

    let mut files = Vec::new();
    visit(root, root, &mut files);
    files
}

#[test]
fn prove_and_verify_all_seven_examples() {
    let mut full_pass_seen = false;
    for relative in EXAMPLES {
        let input = example(relative);

        let prove = rbridge(["prove".as_ref(), input.as_os_str()]);
        assert_success(&format!("prove {relative}"), &prove);

        let verify = rbridge(["verify".as_ref(), input.as_os_str()]);
        assert_success(&format!("verify {relative}"), &verify);
        let stdout = String::from_utf8_lossy(&verify.stdout);
        assert!(
            stdout.contains("Semantic mismatches:  0"),
            "verify {relative} did not report zero mismatches\n{}",
            diagnostic("verify output", &verify)
        );
        let full_pass = stdout.contains("Verdict:              EQUIVALENT (PASS)");
        let partial =
            stdout.contains("Verdict:              PARTIAL (VERIFIED FUNCTIONS EQUIVALENT)");
        assert!(
            full_pass || partial,
            "verify {relative} did not report a PASS or accepted PARTIAL verdict\n{}",
            diagnostic("verify output", &verify)
        );
        assert!(
            !stdout.contains("INCONCLUSIVE") && !stdout.contains("DIVERGENCE"),
            "verify {relative} reported a failing verdict\n{}",
            diagnostic("verify output", &verify)
        );
        full_pass_seen |= full_pass;
    }
    assert!(
        full_pass_seen,
        "none of the seven examples produced a full PASS verdict"
    );
}

#[test]
fn zika_ci_conversion_emits_expected_rattle_artifacts() {
    let temp = TempDir::new("zika");
    let out = temp.path().join("out");
    let output = convert_zika(&out);
    assert_success("convert zika with CI flags", &output);

    for relative in [
        "src/lib.rt",
        "specs/Lib.antt",
        "proofs/Lib.antt",
        "MODULE.bazel",
    ] {
        assert!(
            out.join(relative).is_file(),
            "missing generated artifact {relative}"
        );
    }

    let source = read_text(&out.join("src/lib.rt"));
    assert!(source.contains("pub raw: [u8; 136]"));
    assert!(source.contains("clamp_val_u64"));

    let proofs = read_text(&out.join("proofs/Lib.antt"));
    assert!(proofs.contains("returns = λ known."));
}

#[test]
fn kernel_subsystem_conversion_emits_all_seven_artifacts() {
    let temp = TempDir::new("kernel-subsystem");
    let out = temp.path().join("out");
    let project = example("examples/kernel-subsystem");
    let output = rbridge([
        OsStr::new("convert-project"),
        project.as_os_str(),
        OsStr::new("--to"),
        OsStr::new("rattle"),
        OsStr::new("--dialect"),
        OsStr::new("plain"),
        OsStr::new("--lower-try"),
        OsStr::new("--lower-if-let"),
        OsStr::new("--out"),
        out.as_os_str(),
    ]);
    assert_success("convert kernel-subsystem project", &output);

    let expected = [
        "BUILD.bazel",
        "MODULE.bazel",
        "proofs/Lib.antt",
        "specs/Lib.antt",
        "src/bitmap.rt",
        "src/gdt.rt",
        "src/lib.rt",
    ];
    let expected: Vec<PathBuf> = expected.into_iter().map(PathBuf::from).collect();
    assert_eq!(collect_files(&out), expected);

    let proofs = read_text(&out.join("proofs/Lib.antt"));
    assert!(proofs.contains("returns = λ known."));
}

#[test]
fn unknown_flag_is_rejected() {
    let input = example("examples/verified-math/src/lib.rt");
    let output = rbridge([
        OsStr::new("prove"),
        input.as_os_str(),
        OsStr::new("--definitely-not-a-real-flag"),
    ]);
    assert!(
        !output.status.success(),
        "{}",
        diagnostic("unknown flag unexpectedly succeeded", &output)
    );
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("unknown flag"),
        "{}",
        diagnostic("unknown flag was not diagnosed", &output)
    );
}

#[test]
fn prove_help_succeeds_without_analyzing_input() {
    let output = rbridge(["prove", "--help"]);
    assert_success("prove --help", &output);
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(combined.contains("usage: rbridge prove"));
    assert!(!combined.contains("Formal Analysis Certificate"));
}

#[test]
fn empty_input_is_rejected() {
    let temp = TempDir::new("empty");
    let input = temp.path().join("empty.rs");
    fs::write(&input, "").expect("write empty input");
    let output = rbridge([OsStr::new("prove"), input.as_os_str()]);
    assert!(
        !output.status.success(),
        "{}",
        diagnostic("empty input unexpectedly succeeded", &output)
    );
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("input file is empty"),
        "{}",
        diagnostic("empty input was not diagnosed", &output)
    );
}

#[test]
fn signed_only_input_is_inconclusive_and_rejected() {
    let temp = TempDir::new("signed-only");
    let input = temp.path().join("signed_only.rs");
    fs::write(
        &input,
        "#![no_std]\n\npub fn signed_only(value: i64) -> i64 {\n    value\n}\n",
    )
    .expect("write signed-only input");

    let output = rbridge([OsStr::new("verify"), input.as_os_str()]);
    assert!(
        !output.status.success(),
        "{}",
        diagnostic("signed-only input unexpectedly succeeded", &output)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("Semantic mismatches:  0"),
        "{}",
        diagnostic("signed-only input had unexpected mismatches", &output)
    );
    assert!(
        stdout.contains("INCONCLUSIVE"),
        "{}",
        diagnostic("signed-only input did not report INCONCLUSIVE", &output)
    );
}

#[test]
fn uncached_zika_conversions_are_byte_identical() {
    let temp = TempDir::new("determinism");
    let first = temp.path().join("first");
    let second = temp.path().join("second");

    assert_success("first uncached zika conversion", &convert_zika(&first));
    assert_success("second uncached zika conversion", &convert_zika(&second));

    let first_files = collect_files(&first);
    let second_files = collect_files(&second);
    assert_eq!(first_files, second_files);
    assert!(!first_files.is_empty());

    for relative in first_files {
        let left = fs::read(first.join(&relative)).expect("read first generated file");
        let right = fs::read(second.join(&relative)).expect("read second generated file");
        assert_eq!(left, right, "nondeterministic output in {relative:?}");
    }
}

#[test]
fn zika_rust_rattle_rust_round_trip_compiles_with_warnings_denied() {
    let temp = TempDir::new("round-trip");
    let rattle_out = temp.path().join("rattle");
    let rust_out = temp.path().join("rust");
    let first = convert_zika(&rattle_out);
    assert_success("zika Rust -> Rattle conversion", &first);

    let rattle_source = rattle_out.join("src/lib.rt");
    let second = rbridge([
        OsStr::new("convert"),
        rattle_source.as_os_str(),
        OsStr::new("--to"),
        OsStr::new("rust"),
        OsStr::new("--out"),
        rust_out.as_os_str(),
    ]);
    assert_success("zika Rattle -> Rust conversion", &second);

    let rust_source = rust_out.join("src/lib.rs");
    let source = read_text(&rust_source);
    assert!(
        source.contains("#[no_mangle]"),
        "round-tripped source lost #[no_mangle]"
    );

    let rlib = temp.path().join("libroundtrip.rlib");
    let compile = Command::new("rustc")
        .args([
            OsStr::new("--crate-type"),
            OsStr::new("lib"),
            OsStr::new("--edition"),
            OsStr::new("2021"),
            OsStr::new("-D"),
            OsStr::new("warnings"),
            rust_source.as_os_str(),
            OsStr::new("-o"),
            rlib.as_os_str(),
        ])
        .current_dir(temp.path())
        .output()
        .expect("invoke rustc from PATH");
    assert_success("rustc round-trip compilation", &compile);
    assert!(rlib.is_file(), "rustc did not emit {}", rlib.display());
}

#[test]
fn strict_prove_exits_nonzero_on_unproven_obligations() {
    let lenient = rbridge([
        "prove",
        "examples/kernel-allocator/src/lib.rs",
    ]);
    assert_success("lenient prove", &lenient);

    let strict = rbridge([
        "prove",
        "examples/kernel-allocator/src/lib.rs",
        "--strict",
    ]);
    assert!(
        !strict.status.success(),
        "strict prove should fail when obligations are unproven\n{}",
        diagnostic("strict prove", &strict)
    );

    let fully_proved = rbridge([
        "prove",
        "examples/verified-page-table/src/lib.rs",
        "--strict",
    ]);
    assert_success("strict prove on fully discharged example", &fully_proved);
}

#[test]
fn verify_json_emits_machine_readable_report() {
    let output = rbridge([
        "verify",
        "examples/kernel-allocator/src/lib.rs",
        "--json",
    ]);
    assert_success("verify --json", &output);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.starts_with('{'), "expected JSON object, got: {stdout}");
    assert!(stdout.contains("\"verdict\":\"EQUIVALENT (PASS)\""));
    assert!(stdout.contains("\"mismatches\":0"));
    assert!(stdout.contains("\"functions_verified\":"));
    assert!(stdout.trim_end().ends_with('}'));
}
