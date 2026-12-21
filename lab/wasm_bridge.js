// RattleBridge v1.1.0 — Universal WebAssembly Bridge (Browser & Node.js)
// Loads the real Rust `rb-wasm` binary (`rattle_bridge.wasm`) with zero external deps.

(function (globalScope) {
  "use strict";

  const encoder = new TextEncoder();
  const decoder = new TextDecoder("utf-8");

  function wrapInstance(instance) {
    const exp = instance.exports;

    function readString(ptr, len) {
      const view = new Uint8Array(exp.memory.buffer, ptr, len);
      return decoder.decode(view);
    }

    function callWithString(fn, inputStr, extraArgs) {
      const bytes = encoder.encode(inputStr);
      const ptr = exp.rb_alloc(bytes.length);
      try {
        if (bytes.length > 0) {
          new Uint8Array(exp.memory.buffer, ptr, bytes.length).set(bytes);
        }
        const outPtr = extraArgs
          ? fn(ptr, bytes.length, ...extraArgs)
          : fn(ptr, bytes.length);
        const outLen = exp.rb_last_len();
        return JSON.parse(readString(outPtr, outLen));
      } finally {
        if (bytes.length > 0) {
          exp.rb_free(ptr, bytes.length);
        }
      }
    }

    return {
      version() {
        const ptr = exp.rb_version();
        return readString(ptr, exp.rb_last_len());
      },
      convertRustToRattle(rustSrc) {
        return callWithString(exp.rb_convert_rust_to_rattle, rustSrc);
      },
      convertRattleToRust(rattleSrc) {
        return callWithString(exp.rb_convert_rattle_to_rust, rattleSrc);
      },
      verify(src, isRattle) {
        return callWithString(exp.rb_verify, src, [isRattle ? 1 : 0]);
      },
      prove(src, isRattle) {
        return callWithString(exp.rb_prove, src, [isRattle ? 1 : 0]);
      },
      audit(rustSrc) {
        return callWithString(exp.rb_audit, rustSrc);
      },
    };
  }

  async function loadRattleBridgeWasm(wasmUrlOrBuffer) {
    if (wasmUrlOrBuffer instanceof Uint8Array || wasmUrlOrBuffer instanceof ArrayBuffer) {
      const { instance } = await WebAssembly.instantiate(wasmUrlOrBuffer, {});
      return wrapInstance(instance);
    }
    const url = wasmUrlOrBuffer || "./rattle_bridge.wasm";
    const resp = await fetch(url);
    if (!resp.ok) {
      throw new Error(`Failed to fetch ${url}: ${resp.status}`);
    }
    const bytes = await resp.arrayBuffer();
    const { instance } = await WebAssembly.instantiate(bytes, {});
    return wrapInstance(instance);
  }

  if (typeof module !== "undefined" && module.exports) {
    module.exports = { loadRattleBridgeWasm, wrapInstance };
  } else {
    globalScope.RattleBridgeWasm = { loadRattleBridgeWasm, wrapInstance };
  }
})(typeof globalThis !== "undefined" ? globalThis : window);
