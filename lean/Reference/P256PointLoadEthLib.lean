import Reference.P256PointLoad
import EthLib.Cryptography.Secp256r1.Encoding
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Crypto.P256.PointLoad

open EthLib.Base.ByteOrder (ofBE toLE)
open EthLib.Cryptography
open EthLib.Cryptography.Secp256r1 (Fp Point sec1)

def publicBytes (v : Vector UInt8 65) : ByteArray := ⟨v.toArray⟩

def encodeProjective : Point → Option (Vector UInt8 96)
  | .infinity => none
  | .affine x y => some (fieldBytes x.val ++ fieldBytes y.val ++ fieldBytes 1)

def ethlibReference (v : Vector UInt8 65) :=
  (Point.decodeUncompressed (publicBytes v)).bind encodeProjective

private theorem cast_mod (n : Nat) : ((n % prime : Nat) : ZMod prime) = n :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod _ _)

set_option maxRecDepth 4000 in
private theorem curve_check (x y : Fp) :
    (ShortWeierstrass.Point.affine x y).isOnCurve = onCurve x.val y.val := by
  have nz : Secp256r1.a ≠ 0 := by decide +kernel
  change (y * y == (if Secp256r1.a = 0 then x * x * x + Secp256r1.b else x * x * x + Secp256r1.a * x + Secp256r1.b)) = _
  rw [if_neg nz]
  apply Bool.eq_iff_iff.mpr
  simp only [onCurve, beq_iff_eq, Fin.ext_iff]
  change y.val * y.val % prime = (((x.val * x.val % prime) * x.val % prime +
    (prime - 3) * x.val % prime) % prime + coefficient) % prime ↔ _
  rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff']
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, cast_mod,
    Nat.cast_sub (show 3 ≤ prime by decide), Nat.cast_sub (Nat.mod_lt (3 * x.val) (show 0 < prime by decide)).le,
    ZMod.natCast_self, Nat.cast_ofNat]
  ring_nf

private theorem sizes (v : Vector UInt8 65) : (publicBytes v).size = 65 := v.size_toArray

private theorem extract_x (v : Vector UInt8 65) :
    ((publicBytes v).extract 1 33).data.toList = (v.toList.drop 1).take 32 := by
  simp [Vector.toList, publicBytes, ByteArray.data_extract, Array.toList_extract]

private theorem extract_y (v : Vector UInt8 65) :
    ((publicBytes v).extract 33 65).data.toList = v.toList.drop 33 := by
  simp [Vector.toList, publicBytes, ByteArray.data_extract, Array.toList_extract, List.take_of_length_le]


private theorem read_field (slice : ByteArray) (len : slice.size = 32) :
    Sec1.readField sec1 slice =
      if h : ofBE slice.data.toList < prime then
        .ok (⟨_, h⟩ : Fp)
      else .error (.coordinateTooLarge (ofBE slice.data.toList)) := by
  unfold Sec1.readField Sec1.fieldOfBytes?
  rw [if_pos (show slice.size = sec1.mlen from len)]
  by_cases h : ofBE slice.data.toList < prime <;> simp only [← show prime = Fp.modulus from rfl, h, ↓reduceDIte]

private theorem parameters : sec1.mlen = 32 := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem reference_is_ethlib (v : Vector UInt8 65) : reference v = ethlibReference v := by
  have width := sizes v
  have sx : ((publicBytes v).extract 1 33).size = 32 := by rw [ByteArray.size_extract, width]; decide
  have sy : ((publicBytes v).extract 33 65).size = 32 := by rw [ByteArray.size_extract, width]; decide
  have tag : (publicBytes v)[0]'(by omega) = v[0] := rfl
  unfold ethlibReference Point.decodeUncompressed Point.decode Sec1.decode
  simp only [parameters, width, show 32 + 1 = 33 by rfl, show 2 * 32 + 1 = 65 by rfl,
    show 65 ≠ 1 by decide, show 65 ≠ 33 by decide, ↓reduceDIte, ↓reduceIte]
  rw [tag, read_field _ sx, read_field _ sy, extract_x, extract_y]
  let x := ofBE ((v.toList.drop 1).take 32)
  let y := ofBE (v.toList.drop 33)
  unfold reference coordinates
  by_cases prefixOk : v[0] = 4
  · simp only [prefixOk, ne_eq, not_true_eq_false, ↓reduceIte, beq_self_eq_true, Bool.true_and]
    by_cases hx : x < prime
    · by_cases hy : y < prime
      · simp only [show ofBE ((v.toList.drop 1).take 32) < prime from hx,
          show ofBE (v.toList.drop 33) < prime from hy, ↓reduceDIte, decide_true, Bool.true_and,
          bind, Except.bind]
        simp only [curve_check]
        split
        · rename_i on
          simp only [Sec1.validatePublicKey, reduceCtorEq, ↓reduceIte, curve_check, on, Bool.not_true, Bool.false_eq_true, ne_eq, not_true_eq_false, false_and]
          rfl
        · rfl
      · dsimp only [x, y] at hx hy
        simp only [hx, hy, ↓reduceDIte, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
    · dsimp only [x] at hx
      simp only [hx, ↓reduceDIte, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp [prefixOk, Except.bind, Bind.bind, Except.toOption]
end Crypto.P256.PointLoad
