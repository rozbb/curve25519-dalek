#!/bin/bash

set -ux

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

# Three flags beyond a plain `--preset=aeneas`, each working around something the toolchain
# cannot do yet. Drop them as the upstream gaps close, and check the result still compiles.
#
#   --start-from 'curve25519_dalek::x25519'
#     Translate x25519's call graph rather than the whole crate. Whole-crate extraction does
#     not typecheck at this Aeneas version: the Edwards/Ristretto and multiscalar-multiply
#     code trips duplicate declarations, `expected a product type` and application type
#     mismatches, none of which x25519 reaches. Widen this when a theorem needs more of the
#     crate — and expect to have to fix those errors first.
#
#   --include 'subtle::_'
#     Translate `subtle`'s bodies rather than leaving them foreign. Without it,
#     `ConditionallySelectable::{conditional_assign,conditional_swap}` come out as axioms,
#     and Aeneas's `impl_def` cannot untangle the self-reference in an instance whose
#     defaulted fields it cannot unfold: `impl_def: could not resolve recursive fields`. The
#     Montgomery ladder uses `conditional_swap`, so this is on x25519's path.
#
#   --opaque 'core::iter::adapters::_'
#     Keeps the iterator adapters out of the transparent closure. They are reachable only
#     through bodies Aeneas already fails to translate (see the note at the bottom), so
#     nothing that is currently modelled is lost.
$CHARON cargo --preset=aeneas \
    --start-from 'curve25519_dalek::x25519' \
    --include 'subtle::_' \
    --opaque 'core::iter::adapters::_'

$AENEAS ../curve25519_dalek.llbc -backend lean -loops-to-rec -namespace RustDalekSerial

# Aeneas emits `Iterator` fields that its own Lean model does not declare, so its output does
# not typecheck as it stands. The script explains the gap and drops exactly those fields.
./strip_unmodelled_iterator_fields.py ../Curve25519Dalek.lean

mv ../Curve25519Dalek.lean ./lean/ExtractedRustSerial.lean
rm ../curve25519_dalek.llbc

# Note: Aeneas cannot translate four bodies on this path and writes `sorry` for each. The one
# that matters is `MontgomeryPoint * Scalar` — the ladder itself — which fails with "Can't
# copy a mutable borrow". `lean/TopLevelTheorems.lean` says what that costs the theorem.
