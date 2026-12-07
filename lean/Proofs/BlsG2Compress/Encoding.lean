import Reference.BlsG2Compress
import Proofs.ChaCha20.KernelBV

namespace Crypto.BlsG2Compress

open Crypto.BlsG2Neg (Point)
open EthLib.Cryptography.Bls (Fp Fp2 G2)

def fieldBytes (x : Fp) : Vector UInt8 48 :=
  ⟨x.toBytesBE.data, Fp.size_toBytesBE x⟩

def quadraticBytes (x : Fp2) : Vector UInt8 96 :=
  ⟨(G2.fp2ToBytes x).data, G2.size_fp2ToBytes x⟩

theorem quadratic_order (x : Fp2) : quadraticBytes x = (fieldBytes x.c1).append (fieldBytes x.c0) := by
  apply Vector.toArray_inj.mp
  change (G2.fp2ToBytes x).data = x.c1.toBytesBE.data ++ x.c0.toBytesBE.data
  exact ByteArray.data_append

def flags (infinity sign : Bool) : UInt8 :=
  (0x80 ||| (if infinity then 0x40 else 0)) ||| (if sign then 0x20 else 0)

/-- The native path writes the field bytes in c1/c0 order before setting the flags. -/
def encode (p : G2) : Vector UInt8 96 :=
  let (x, y) := p.toAffine
  let bytes := quadraticBytes x
  bytes.set 0 (bytes[0] ||| flags p.isInfinity (Fp2.signBit y))

private theorem bytes_zero : quadraticBytes (0 : Fp2) = Vector.replicate 96 0 := by decide +kernel
private theorem sign_zero : Fp2.signBit (0 : Fp2) = false := by decide +kernel

private theorem infinity_affine (p : G2) (h : p.isInfinity = true) : p.toAffine = (0, 0) := by
  change (if p.isInfinity then (0, 0) else _) = (0, 0)
  rw [if_pos h]

private theorem sign_flags (a : UInt8) : a ||| flags false true = a ||| 0x80 ||| 0x20 := by
  apply UInt8.toBitVec_inj.mp
  simp only [flags, Bool.false_eq_true, ↓reduceIte, UInt8.toBitVec_or]
  bv_kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3500000 in
theorem encode_agrees (p : G2) : encode p = G2.compress p := by
  cases h : p.isInfinity with
  | true =>
    unfold encode G2.compress
    rw [if_pos h]
    simp only [Id.run, infinity_affine p h, h, bytes_zero, sign_zero]
    simp [G2.infinityBytes, flags, pure, show (128 : UInt8) ||| 64 = 192 by decide +kernel]
  | false =>
    unfold encode G2.compress
    rw [if_neg (by simp only [h, Bool.false_eq_true, not_false_eq_true])]
    have compression (v : Vector UInt8 96) :
        (v.set 0 (v[0] ||| 0x80)).set 0 ((v.set 0 (v[0] ||| 0x80))[0] ||| 0x20) =
          v.set 0 (v[0] ||| 0x80 ||| 0x20) := by
      apply Vector.ext
      intro i hi
      by_cases eq : i = 0 <;> simp [eq]
    cases sign : Fp2.signBit p.toAffine.2 with
    | false =>
      simp only [h, sign, show ∀ a : UInt8, a ||| flags false false = a ||| 0x80 from fun _ => rfl]
      rfl
    | true =>
      simp only [h, sign, sign_flags]
      exact (compression (quadraticBytes p.toAffine.1)).symm

theorem native_reference (p : Point) : encode (Crypto.BlsG2Affine.decode p) = reference p :=
  encode_agrees _

end Crypto.BlsG2Compress
