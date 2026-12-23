use rb_core::Frontend;
use rb_rust_frontend::RustFrontend;
use std::panic::{catch_unwind, AssertUnwindSafe};

#[path = "../../rb-rattle-frontend/src/lib.rs"]
mod rattle_frontend;

use rattle_frontend::RattleFrontend;

const TOKEN_SOUP_CASES: usize = 2_000;
const MUTATION_CASES: usize = 512;

const ASCII_FRAGMENTS: &[&str] = &[
    "fn",
    "pub",
    "struct",
    "enum",
    "impl",
    "trait",
    "while",
    "if",
    "else",
    "let",
    "match",
    "unsafe",
    "extern",
    "const",
    "static",
    "mut",
    "return",
    "move",
    "where",
    "async",
    "u8",
    "u64",
    "Result",
    "Self",
    "#[no_mangle]",
    "#![no_std]",
    "->",
    "=>",
    "::",
    "<",
    ">",
    "<=",
    ">=",
    "=",
    "==",
    "!=",
    "&&",
    "||",
    "?",
    "..",
    "..=",
    "...",
    "{",
    "}",
    "(",
    ")",
    "[",
    "]",
    ";",
    ",",
    ":",
    "&",
    "*",
    "+",
    "-",
    "/",
    "%",
    "!",
    "_",
    "0",
    "1",
    "42",
    "0xff",
    "1_000u64",
    "'a",
    "'static",
    "true",
    "false",
    "\"string\"",
    "'x'",
    "// line comment\n",
    "/* nested /* block */ comment */",
    "\n",
    "  ",
    "\\",
];

const UTF8_FRAGMENTS: &[&str] = &[
    "λ", "μ", "ℕ", "ℤ", "α", "β", "≡", "≤", "≥", "→", "∀", "∃", "𝓁", "☃", "💥", "日本", "é",
    "\u{0301}",
];

const RUST_SEED: &str = r#"#![no_std]

#[no_mangle]
pub extern "C" fn checksum(seed: u64, flag: bool) -> u64 {
    let mut value = seed;
    if flag {
        value = value.wrapping_add(1);
    } else {
        value = value.wrapping_sub(1);
    }
    match value {
        0 => 1,
        _ => value,
    }
}
"#;

struct Lcg {
    state: u64,
}

impl Lcg {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next(&mut self) -> u64 {
        self.state = self
            .state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.state
    }

    fn below(&mut self, upper: usize) -> usize {
        if upper == 0 {
            0
        } else {
            (self.next() % upper as u64) as usize
        }
    }

    fn choose<'a>(&mut self, choices: &'a [&'a str]) -> &'a str {
        choices[self.below(choices.len())]
    }
}

fn random_fragment(random: &mut Lcg) -> &'static str {
    if random.below(5) == 0 {
        random.choose(UTF8_FRAGMENTS)
    } else {
        random.choose(ASCII_FRAGMENTS)
    }
}

fn token_soup(random: &mut Lcg) -> String {
    let fragment_count = random.below(65);
    let mut source = String::new();
    for _ in 0..fragment_count {
        source.push_str(random_fragment(random));
        if source.len() >= 512 {
            break;
        }
    }
    source
}

fn char_boundaries(source: &str) -> Vec<usize> {
    let mut boundaries: Vec<usize> = source.char_indices().map(|(index, _)| index).collect();
    boundaries.push(source.len());
    boundaries
}

fn boundary(random: &mut Lcg, source: &str) -> usize {
    let boundaries = char_boundaries(source);
    boundaries[random.below(boundaries.len())]
}

fn mutate_seed(random: &mut Lcg) -> String {
    let mut source = RUST_SEED.to_string();
    let rounds = 1 + random.below(3);
    for _ in 0..rounds {
        match random.below(4) {
            0 => {
                let end = boundary(random, &source);
                source.truncate(end);
            }
            1 => {
                let at = boundary(random, &source);
                source.insert_str(at, random_fragment(random));
            }
            2 => {
                let mut start = boundary(random, &source);
                let mut end = boundary(random, &source);
                if start > end {
                    std::mem::swap(&mut start, &mut end);
                }
                let replacement = random_fragment(random);
                source.replace_range(start..end, replacement);
            }
            _ => {
                let mut start = boundary(random, &source);
                let mut end = boundary(random, &source);
                if start > end {
                    std::mem::swap(&mut start, &mut end);
                }
                source.replace_range(start..end, "");
            }
        }
    }
    source
}

fn exercise<F: Frontend, I>(frontend: &F, label: &str, cases: I)
where
    I: IntoIterator<Item = (usize, String)>,
{
    for (case, source) in cases {
        let outcome = catch_unwind(AssertUnwindSafe(|| {
            match frontend.analyze_source("fuzz", &source) {
                Ok(_) | Err(_) => {}
            }
        }));
        assert!(
            outcome.is_ok(),
            "{label} panicked on case {case}\nsource: {source:?}"
        );
    }
}

#[test]
fn rust_frontend_survives_two_thousand_token_soup_cases() {
    let mut random = Lcg::new(0x5eed_1234_abcd_ef01);
    let cases = (0..TOKEN_SOUP_CASES).map(|case| (case, token_soup(&mut random)));
    exercise(&RustFrontend::new(), "RustFrontend token soup", cases);
}

#[test]
fn rattle_frontend_survives_two_thousand_token_soup_cases() {
    let mut random = Lcg::new(0x5eed_9876_5432_10ff);
    let cases = (0..TOKEN_SOUP_CASES).map(|case| (case, token_soup(&mut random)));
    exercise(&RattleFrontend::new(), "RattleFrontend token soup", cases);
}

#[test]
fn rust_frontend_survives_structured_seed_mutations() {
    let seeded = RustFrontend::new().analyze_source("seed", RUST_SEED);
    assert!(seeded.is_ok(), "valid seed failed to parse: {seeded:?}");

    let mut random = Lcg::new(0x0ddc_0ffe_e15e_beef);
    let cases = (0..MUTATION_CASES).map(|case| (case, mutate_seed(&mut random)));
    exercise(
        &RustFrontend::new(),
        "RustFrontend structured mutation",
        cases,
    );
}

#[test]
fn rattle_frontend_survives_structured_seed_mutations() {
    let mut random = Lcg::new(0x0ddc_0ffe_e15e_cafe);
    let cases = (0..MUTATION_CASES).map(|case| (case, mutate_seed(&mut random)));
    exercise(
        &RattleFrontend::new(),
        "RattleFrontend structured mutation",
        cases,
    );
}
