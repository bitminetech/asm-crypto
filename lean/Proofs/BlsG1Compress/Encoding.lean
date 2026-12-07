import Reference.BlsG1Compress
import Proofs.BlsG1Affine.Arithmetic
import Proofs.ChaCha20.KernelBV
import Reference.BlsFpToBytes
import Reference.BlsFpSignBit

namespace Crypto.BlsG1Compress

open EthLib.Cryptography.Bls (Fp G1)
open EthLib.Base.ByteOrder (ofLE toLE toBE)
open EthLib.Cryptography (Montgomery)
open Crypto.BlsG1Neg (Point)

def fieldBytes (x : Fp) : Vector UInt8 48 :=
  ⟨x.toBytesBE.data, Fp.size_toBytesBE x⟩

def flags (infinity sign : Bool) : UInt8 :=
  (0x80 ||| (if infinity then 0x40 else 0)) ||| (if sign then 0x20 else 0)

/-- The assembly sets both flag bits after serializing affine x. -/
def encode (p : G1 Fp) : Vector UInt8 48 :=
  let (x, y) := p.toAffine
  let bytes := fieldBytes x
  bytes.set 0 (bytes[0] ||| flags p.isInfinity (Fp.signBit y))

private theorem bytes_zero : fieldBytes (0 : Fp) = Vector.replicate 48 0 := by decide +kernel
private theorem sign_zero : Fp.signBit (0 : Fp) = false := by decide +kernel

private theorem infinity_affine (p : G1 Fp) (h : p.isInfinity = true) :
    p.toAffine = (0, 0) := by
  change (if p.isInfinity then (0, 0) else _) = (0, 0)
  rw [if_pos h]

private theorem sign_flags (a : UInt8) :
    a ||| flags false true = a ||| 0x80 ||| 0x20 := by
  apply UInt8.toBitVec_inj.mp
  simp only [flags, Bool.false_eq_true, ↓reduceIte, UInt8.toBitVec_or]
  bv_kernel

private theorem plain_flags (a : UInt8) : a ||| flags false false = a ||| 0x80 := by rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3500000 in
theorem encode_agrees (p : G1 Fp) : encode p = G1.compress p := by
  cases h : p.isInfinity with
  | true =>
    unfold encode G1.compress
    rw [if_pos h]
    simp only [Id.run, infinity_affine p h, h, bytes_zero, sign_zero]
    simp [G1.infinityBytes, flags, pure, show (128 : UInt8) ||| 64 = 192 by decide +kernel]
  | false =>
    unfold encode G1.compress
    rw [if_neg (by simp only [h, Bool.false_eq_true, not_false_eq_true])]
    have compression (v : Vector UInt8 48) :
        (v.set 0 (v[0] ||| 0x80)).set 0 ((v.set 0 (v[0] ||| 0x80))[0] ||| 0x20) =
          v.set 0 (v[0] ||| 0x80 ||| 0x20) := by
      apply Vector.ext
      intro i hi
      by_cases eq : i = 0 <;> simp [eq]
    cases sign : Fp.signBit p.toAffine.2 with
    | false =>
      simp only [h, sign, plain_flags]
      rfl
    | true =>
      simp only [h, sign, sign_flags]
      exact (compression (fieldBytes p.toAffine.1)).symm

theorem native_reference (p : Point) : encode (Crypto.BlsG1Affine.decode p) = reference p :=
  encode_agrees _

end Crypto.BlsG1Compress
