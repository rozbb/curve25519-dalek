#!/bin/bash

set -eux

AENEAS_VERSION="b59d5188c082f704a418c7cb4e52ad69328002d1"

CHARON="nix run github:AeneasVerif/aeneas/${AENEAS_VERSION}#charon \
    --extra-experimental-features nix-command \
    --extra-experimental-features flakes \
    --"
AENEAS="nix run github:AeneasVerif/aeneas/${AENEAS_VERSION} \
    --extra-experimental-features nix-command \
    --extra-experimental-features flakes \
    --"

export RUSTFLAGS='--cfg curve25519_dalek_backend="serial"'

# Three flags beyond a plain `--preset=aeneas`.
#
#   --start-from 'curve25519_dalek::x25519'
#     Translate x25519's call graph rather than the whole crate. Whole-crate extraction does
#     not typecheck at this Aeneas version: the Edwards/Ristretto and multiscalar-multiply
#     code trips duplicate declarations, `expected a product type` and application type
#     mismatches, none of which x25519 reaches. Widen this when a theorem needs more of the
#     crate — and expect to have to fix those errors first.
#
#   --include 'subtle::_'
#     Translate `subtle`'s bodies rather than leaving them foreign. Without it
#     `ConditionallySelectable`'s methods are opaque, and Aeneas's `impl_def` cannot build an
#     instance whose defaulted fields it is unable to unfold: `impl_def: could not resolve
#     recursive fields`. The Montgomery ladder is on x25519's path, so this matters.
#
#   --opaque 'subtle::black_box'
#     `black_box` reads through a raw pointer (`core::ptr::read_volatile(&input)`), which
#     Charon cannot translate at all — left alone it fails the whole function. Opaque, it
#     becomes the one external function of the extraction, and
#     `lean/ExtractedRustSerial/FunsExternal.lean` gives it its meaning by hand.
#
#   -- --no-default-features
#     Everything after the bare `--` goes to `cargo build`. Of the default features only
#     `zeroize` reaches x25519, and only as the ladder's scrub of the last scalar bit.
#     `Zeroize::zeroize` also writes through a raw pointer, so this keeps it out.
#     The scrub is a no-op on the value `x25519` computes, so what is proved about this build
#     holds of the default build too.
$CHARON cargo --preset=aeneas \
    --start-from 'curve25519_dalek::x25519' \
    --include 'subtle::_' \
    --opaque 'subtle::black_box' \
    -- --no-default-features

# `-split-files` puts the external functions in a file of their own, so that the models we
# write for them are not overwritten by the next extraction. Aeneas writes
# `FunsExternal_Template.lean`; `FunsExternal.lean` next to it is ours and is not generated.
# `-subdir` keeps the generated modules under `ExtractedRustSerial.`, which is what
# `lean/ExtractedRustSerial.lean` and `Funs.lean`'s own imports expect.
$AENEAS ../curve25519_dalek.llbc -backend lean -loops-to-rec -namespace RustDalekSerial \
    -split-files -subdir ExtractedRustSerial -dest ./lean

# The template is only ever a starting point for `FunsExternal.lean`; keep it out of the tree.
# If a later extraction pulls in an external function that `FunsExternal.lean` does not define,
# `lake build` will say so — recover the signature by re-running this without the `rm`.
rm ./lean/ExtractedRustSerial/FunsExternal_Template.lean
rm ../curve25519_dalek.llbc
