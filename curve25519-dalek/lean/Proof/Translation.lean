import Proof.ScalarMul

/-!
# The byte translation

`TopLevelTheorems.x25519_eq_scalarMul` is stated across two byte types: the extracted code
passes Rust's `[u8; 32]`, which Aeneas models as `Aeneas.Std.Array Aeneas.Std.U8 32#usize`,
while the specification takes `Vector UInt8 32`. `ofRustBytes` and `toRustBytes` are the
translations between them, and they are part of what a reviewer of that theorem has to check: a
wrong translation would make it say something other than what it appears to say.

The rest of the file checks them against the three places RFC 7748 reads or writes bytes —
`decodeUCoordinate`, `decodeScalar` and `encodeUCoordinate` — and ends with
`ladder_eq_x25519`, which puts the ladder's answer into the specification's vocabulary. That
lemma and `eq_ok_of_spec` are all the top-level theorem needs.
-/

open Aeneas.Std WeierstrassCurve Kummer Field
open X25519

set_option maxRecDepth 100000

namespace TopLevelTheorems

/-- A 32-byte Rust array, read as the byte vector the specification takes. -/
def ofRustBytes (a : Aeneas.Std.Array Aeneas.Std.U8 32#usize) : Vector UInt8 32 :=
  Vector.ofFn fun i => (a.val.map fun b => UInt8.ofNat b.val).getD i.val 0

/-- A specification byte vector, written back as the 32-byte Rust array the extracted code
returns. -/
def toRustBytes (v : Vector UInt8 32) : Aeneas.Std.Array Aeneas.Std.U8 32#usize :=
  Aeneas.Std.Array.make 32#usize (v.toList.map fun b => ⟨b.toBitVec⟩) (by simp)

/-! ## The two decodings the translation has to agree with -/

theorem decodeLittleEndian_vec (v : Vector UInt8 32) :
    decodeLittleEndian v.toList =
      v[0].toNat + v[1].toNat * 2 ^ 8 + v[2].toNat * 2 ^ 16 + v[3].toNat * 2 ^ 24 + v[4].toNat *
      2 ^ 32 + v[5].toNat * 2 ^ 40 + v[6].toNat * 2 ^ 48 + v[7].toNat * 2 ^ 56 + v[8].toNat * 2
      ^ 64 + v[9].toNat * 2 ^ 72 + v[10].toNat * 2 ^ 80 + v[11].toNat * 2 ^ 88 + v[12].toNat * 2
      ^ 96 + v[13].toNat * 2 ^ 104 + v[14].toNat * 2 ^ 112 + v[15].toNat * 2 ^ 120 + v[16].toNat
      * 2 ^ 128 + v[17].toNat * 2 ^ 136 + v[18].toNat * 2 ^ 144 + v[19].toNat * 2 ^ 152 +
      v[20].toNat * 2 ^ 160 + v[21].toNat * 2 ^ 168 + v[22].toNat * 2 ^ 176 + v[23].toNat * 2 ^
      184 + v[24].toNat * 2 ^ 192 + v[25].toNat * 2 ^ 200 + v[26].toNat * 2 ^ 208 + v[27].toNat
      * 2 ^ 216 + v[28].toNat * 2 ^ 224 + v[29].toNat * 2 ^ 232 + v[30].toNat * 2 ^ 240 +
      v[31].toNat * 2 ^ 248 := by
  have hv : v = Vector.ofFn (fun i : Fin 32 => v[i.val]) := by ext i hi; simp
  rw [hv]
  simp only [decodeLittleEndian, Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero,
    List.foldr_cons, List.foldr_nil, Nat.shiftLeft_eq, Vector.getElem_ofFn, Fin.isValue]
  norm_num
  ring

theorem ofRustBytes_get (a : Aeneas.Std.Array Aeneas.Std.U8 32#usize) (j : Nat) (hj : j < 32) :
    ((ofRustBytes a)[j]'hj).toNat = byteAt a j := by
  have hl : a.val.length = 32 := a.property
  simp only [ofRustBytes, Vector.getElem_ofFn, byteAt]
  rw [List.getD_eq_getElem _ _ (by simp [hl]; omega)]
  rw [List.getElem_map, ← Field.getElem_bang _ _ (by omega)]
  refine UInt8.toNat_ofNat_of_lt ?_
  rw [Field.getElem_bang _ _ (by omega)]
  exact byteAt_lt a j

theorem toRustBytes_byteAt (v : Vector UInt8 32) (j : Nat) (hj : j < 32) :
    byteAt (toRustBytes v) j = (v[j]'hj).toNat := by
  simp only [toRustBytes, byteAt, Aeneas.Std.Array.make]
  rw [← Field.getElem_bang _ _ (by simp; omega)]
  simp only [List.getElem_map]
  rfl

theorem decodeUCoordinate_eq (a : Aeneas.Std.Array Aeneas.Std.U8 32#usize) :
    decodeUCoordinate (ofRustBytes a) = bytesVal a % 2 ^ 255 := by
  simp only [decodeUCoordinate, decodeLittleEndian_vec, Vector.getElem_set]
  norm_num
  rw [ofRustBytes_get a 0 (by norm_num), ofRustBytes_get a 1 (by norm_num), ofRustBytes_get a 2
    (by norm_num), ofRustBytes_get a 3 (by norm_num), ofRustBytes_get a 4 (by norm_num),
    ofRustBytes_get a 5 (by norm_num), ofRustBytes_get a 6 (by norm_num), ofRustBytes_get a 7
    (by norm_num), ofRustBytes_get a 8 (by norm_num), ofRustBytes_get a 9 (by norm_num),
    ofRustBytes_get a 10 (by norm_num), ofRustBytes_get a 11 (by norm_num), ofRustBytes_get a 12
    (by norm_num), ofRustBytes_get a 13 (by norm_num), ofRustBytes_get a 14 (by norm_num),
    ofRustBytes_get a 15 (by norm_num), ofRustBytes_get a 16 (by norm_num), ofRustBytes_get a 17
    (by norm_num), ofRustBytes_get a 18 (by norm_num), ofRustBytes_get a 19 (by norm_num),
    ofRustBytes_get a 20 (by norm_num), ofRustBytes_get a 21 (by norm_num), ofRustBytes_get a 22
    (by norm_num), ofRustBytes_get a 23 (by norm_num), ofRustBytes_get a 24 (by norm_num),
    ofRustBytes_get a 25 (by norm_num), ofRustBytes_get a 26 (by norm_num), ofRustBytes_get a 27
    (by norm_num), ofRustBytes_get a 28 (by norm_num), ofRustBytes_get a 29 (by norm_num),
    ofRustBytes_get a 30 (by norm_num), ofRustBytes_get a 31 (by norm_num)]
  rw [show UInt8.toNat 127 = 127 from rfl,
    show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have b0 := byteAt_lt a 0
  have b1 := byteAt_lt a 1
  have b2 := byteAt_lt a 2
  have b3 := byteAt_lt a 3
  have b4 := byteAt_lt a 4
  have b5 := byteAt_lt a 5
  have b6 := byteAt_lt a 6
  have b7 := byteAt_lt a 7
  have b8 := byteAt_lt a 8
  have b9 := byteAt_lt a 9
  have b10 := byteAt_lt a 10
  have b11 := byteAt_lt a 11
  have b12 := byteAt_lt a 12
  have b13 := byteAt_lt a 13
  have b14 := byteAt_lt a 14
  have b15 := byteAt_lt a 15
  have b16 := byteAt_lt a 16
  have b17 := byteAt_lt a 17
  have b18 := byteAt_lt a 18
  have b19 := byteAt_lt a 19
  have b20 := byteAt_lt a 20
  have b21 := byteAt_lt a 21
  have b22 := byteAt_lt a 22
  have b23 := byteAt_lt a 23
  have b24 := byteAt_lt a 24
  have b25 := byteAt_lt a 25
  have b26 := byteAt_lt a 26
  have b27 := byteAt_lt a 27
  have b28 := byteAt_lt a 28
  have b29 := byteAt_lt a 29
  have b30 := byteAt_lt a 30
  have b31 := byteAt_lt a 31
  simp only [bytesVal]
  omega

theorem decodeScalar_eq (a : Aeneas.Std.Array Aeneas.Std.U8 32#usize) :
    decodeScalar (ofRustBytes a) = clampedVal a := by
  simp only [decodeScalar, decodeLittleEndian_vec, Vector.getElem_set]
  norm_num
  rw [ofRustBytes_get a 0 (by norm_num), ofRustBytes_get a 1 (by norm_num), ofRustBytes_get a 2
    (by norm_num), ofRustBytes_get a 3 (by norm_num), ofRustBytes_get a 4 (by norm_num),
    ofRustBytes_get a 5 (by norm_num), ofRustBytes_get a 6 (by norm_num), ofRustBytes_get a 7
    (by norm_num), ofRustBytes_get a 8 (by norm_num), ofRustBytes_get a 9 (by norm_num),
    ofRustBytes_get a 10 (by norm_num), ofRustBytes_get a 11 (by norm_num), ofRustBytes_get a 12
    (by norm_num), ofRustBytes_get a 13 (by norm_num), ofRustBytes_get a 14 (by norm_num),
    ofRustBytes_get a 15 (by norm_num), ofRustBytes_get a 16 (by norm_num), ofRustBytes_get a 17
    (by norm_num), ofRustBytes_get a 18 (by norm_num), ofRustBytes_get a 19 (by norm_num),
    ofRustBytes_get a 20 (by norm_num), ofRustBytes_get a 21 (by norm_num), ofRustBytes_get a 22
    (by norm_num), ofRustBytes_get a 23 (by norm_num), ofRustBytes_get a 24 (by norm_num),
    ofRustBytes_get a 25 (by norm_num), ofRustBytes_get a 26 (by norm_num), ofRustBytes_get a 27
    (by norm_num), ofRustBytes_get a 28 (by norm_num), ofRustBytes_get a 29 (by norm_num),
    ofRustBytes_get a 30 (by norm_num), ofRustBytes_get a 31 (by norm_num)]
  rw [show UInt8.toNat 248 = 248 from rfl, show UInt8.toNat 127 = 127 from rfl,
    show UInt8.toNat 64 = 64 from rfl]
  simp only [clampedVal]
  ring

theorem encode_bytesVal (x : BaseField) :
    bytesVal (toRustBytes (encodeUCoordinate x)) = x.val := by
  have hx : x.val < 2 ^ 255 := lt_trans (ZMod.val_lt x) (by simp only [p]; norm_num)
  simp only [bytesVal]
  rw [toRustBytes_byteAt _ 0 (by norm_num), toRustBytes_byteAt _ 1 (by norm_num),
    toRustBytes_byteAt _ 2 (by norm_num), toRustBytes_byteAt _ 3 (by norm_num),
    toRustBytes_byteAt _ 4 (by norm_num), toRustBytes_byteAt _ 5 (by norm_num),
    toRustBytes_byteAt _ 6 (by norm_num), toRustBytes_byteAt _ 7 (by norm_num),
    toRustBytes_byteAt _ 8 (by norm_num), toRustBytes_byteAt _ 9 (by norm_num),
    toRustBytes_byteAt _ 10 (by norm_num), toRustBytes_byteAt _ 11 (by norm_num),
    toRustBytes_byteAt _ 12 (by norm_num), toRustBytes_byteAt _ 13 (by norm_num),
    toRustBytes_byteAt _ 14 (by norm_num), toRustBytes_byteAt _ 15 (by norm_num),
    toRustBytes_byteAt _ 16 (by norm_num), toRustBytes_byteAt _ 17 (by norm_num),
    toRustBytes_byteAt _ 18 (by norm_num), toRustBytes_byteAt _ 19 (by norm_num),
    toRustBytes_byteAt _ 20 (by norm_num), toRustBytes_byteAt _ 21 (by norm_num),
    toRustBytes_byteAt _ 22 (by norm_num), toRustBytes_byteAt _ 23 (by norm_num),
    toRustBytes_byteAt _ 24 (by norm_num), toRustBytes_byteAt _ 25 (by norm_num),
    toRustBytes_byteAt _ 26 (by norm_num), toRustBytes_byteAt _ 27 (by norm_num),
    toRustBytes_byteAt _ 28 (by norm_num), toRustBytes_byteAt _ 29 (by norm_num),
    toRustBytes_byteAt _ 30 (by norm_num), toRustBytes_byteAt _ 31 (by norm_num)]
  simp only [encodeUCoordinate, Vector.getElem_ofFn,
    Nat.shiftRight_eq_div_pow]
  norm_num
  omega

theorem eq_ok_of_spec {α} {x : Aeneas.Std.Result α} {q : Aeneas.Std.WP.Post α}
    (h : Aeneas.Std.WP.spec x q) : ∃ v, x = .ok v ∧ q v := by
  cases x with
  | ok v => exact ⟨v, rfl, by simpa using h⟩
  | fail e => simp at h
  | div => simp at h

/-! ## The ladder's answer, in the specification's vocabulary -/

/-- Everything the correspondence needs, on one line: the number the ladder computes from `u`
and the clamped bytes `c` is the number `X25519.x25519` writes out. -/
theorem ladder_eq_x25519 (u k c : Aeneas.Std.Array Aeneas.Std.U8 32#usize)
    (hc : bytesVal c = clampedVal k) :
    (Kummer.readout (ladderLoop (bitAt c) (uOf u) 255 ((1, 0), (uOf u, 1)) false)).val
      = bytesVal (toRustBytes (X25519.x25519 (ofRustBytes k) (ofRustBytes u))) := by
  have hbits : Kummer.bitsBelow (bitAt c) 255 = clampedVal k := by
    rw [bitsBelow_bitAt_255 c (by rw [hc]; exact clampedVal_lt k), hc]
  have huu : uOf u = ((decodeUCoordinate (ofRustBytes u) : Nat) : BaseField) := by
    rw [uOf, decodeUCoordinate_eq]
  rw [X25519.x25519, scalarMulGeneric, encode_bytesVal]
  refine congrArg _ ?_
  rw [Kummer.ladder_eq_spec (uOf u) (clampedVal k) (eight_dvd_clampedVal k) (bitAt c) hbits,
    huu, ← decodeScalar_eq k]

end TopLevelTheorems
