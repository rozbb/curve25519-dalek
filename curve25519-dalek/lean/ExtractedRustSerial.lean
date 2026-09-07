import ExtractedRustSerial.Funs

/-!
# `curve25519_dalek::x25519` and its call graph, as extracted

Everything under `ExtractedRustSerial.` is written by `../extract_rust_to_lean.sh`, with one
exception: `ExtractedRustSerial.FunsExternal` holds the models for the functions Charon leaves
foreign, and is written by hand. This file, which only gathers them, is hand-written too.

| Module | |
| --- | --- |
| `ExtractedRustSerial.Types` | the Rust types (generated) |
| `ExtractedRustSerial.Funs` | the Rust functions (generated) |
| `ExtractedRustSerial.FunsExternal` | what the foreign functions mean (hand-written, trusted) |
-/
