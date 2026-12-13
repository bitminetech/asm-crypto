import Proofs.BlsFpPow.RISCVCopyValue
import Proofs.BlsPsi2.X86ADXAffineRights

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXAffineConstants : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpPow.RISCV64 (ReadSame)

private theorem affine_constant_bytes {base : Val} {c : Invocation base} {s : Cpu}
    (e : AffineEntry c s) (p : Val)
    (held : Crypto.BlsG2Affine.X86_64.constants s p) :
    (byteView s.mem).cells p = (byteView c.cpu.mem).cells p := by
  have owned := affine_const_member e p held
  have out : ¬(frame c.cpu).Contains p := fun h => c.separated p (.inr h) (.inr (.inl owned))
  exact congrArg (fun b => some (none,b)) (e.unchanged p out)

structure AffineConstants {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  exponent : (readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.exponentArea true
    (Crypto.BlsG2Affine.X86_64.inverseBase s)).base).value = EthLib.Cryptography.Bls.Fp.modulus-2
  one : (readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.oneArea true
    (Crypto.BlsG2Affine.X86_64.inverseBase s)).base).value = Crypto.BlsFpPow.montgomeryOne
  pool : readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.pool true
    (Crypto.BlsG2Affine.X86_64.inverseBase s)).base = modulusWords
  inverse : s.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool true
    (Crypto.BlsG2Affine.X86_64.inverseBase s)).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inverseAddMatch : readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.addPool true (Crypto.BlsG2Affine.X86_64.inverseBase s)).base = modulusWords
  inverseNegateMatch : readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.negPool true (Crypto.BlsG2Affine.X86_64.inverseBase s)).base = modulusWords
  multiplyModulus : ∀ op, readLimbs s.mem (Crypto.BlsG2Affine.X86_64.multiplyPool s op).base = modulusWords
  multiplyInverse : s.mem.readSize .q ((Crypto.BlsG2Affine.X86_64.multiplyPool s .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squareModulus : ∀ op, readLimbs s.mem (Crypto.BlsG2Affine.X86_64.squarePool s op).base = modulusWords
  squareInverse : s.mem.readSize .q ((Crypto.BlsG2Affine.X86_64.squarePool s .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem affine_constants_match {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s) :
    AffineConstants c s := by
  let addr := affineInverseBase base c.cpu
  have h : Crypto.BlsG2Affine.X86_64.inverseBase s = addr := affine_inverse_address e
  have raw (r : Region) (valid : r.Valid) (fit : 48 ≤ r.bytes)
      (hold : ∀ p, r.Contains p → Crypto.BlsG2Affine.X86_64.constants s p) :
      readLimbs s.mem r.base = readLimbs c.cpu.mem r.base := by
    rw [limbs_view,limbs_view]
    have equal : ReadSame (byteView s.mem) (byteView c.cpu.mem) r := by
      intro p hp
      apply affine_constant_bytes e p
      exact hold p hp
    exact equal.limbs valid fit
  have extraWord (r : Region) (valid : r.Valid) (width : 56 ≤ r.bytes)
      (held : ∀ p, r.Contains p → Crypto.BlsG2Affine.X86_64.constants s p) :
      s.mem.readSize .q (r.base + 48#64) = c.cpu.mem.readSize .q (r.base + 48#64) := by
    have same : ReadSame (byteView s.mem) (byteView c.cpu.mem) r :=
      fun p hit => affine_constant_bytes e p (held p hit)
    simpa only [byteView_read64] using same.word valid 48 width
  constructor
  · rw [h,raw _ c.exponentValid (by change 48 ≤ 48; decide) (fun p hp => by left; unfold Crypto.BlsG2Affine.X86_64.inverseConstants; rw [h]; exact .inl hp)]
    exact c.exponentMatch
  · rw [h,raw _ c.affineOneValid (by change 48 ≤ 48; decide) (fun p hp => by left; unfold Crypto.BlsG2Affine.X86_64.inverseConstants; rw [h]; exact .inr (.inl hp))]
    exact c.affineOneMatch
  · rw [h,raw _ c.affinePoolValid (by change 48 ≤ 56; decide) (fun p hp => by left; unfold Crypto.BlsG2Affine.X86_64.inverseConstants; rw [h]; exact .inr (.inr (.inl hp)))]
    exact c.affinePoolMatch
  · rw [h, extraWord _ c.affinePoolValid (by change 56 ≤ 56; decide) (fun _ hp => by
      left; unfold Crypto.BlsG2Affine.X86_64.inverseConstants; rw [h]; exact .inr (.inr (.inl hp)))]
    exact c.affineInverseMatch
  · rw [h,raw _ c.inverseAddValid (by change 48 ≤ 48; decide) (fun p hp => by
      left; unfold Crypto.BlsG2Affine.X86_64.inverseConstants; rw [h]; exact .inr (.inr (.inr (.inl hp))))]
    exact c.inverseAddMatch
  · rw [h,raw _ c.inverseNegateValid (by change 48 ≤ 48; decide) (fun p hp => by
      left; unfold Crypto.BlsG2Affine.X86_64.inverseConstants; rw [h]; exact .inr (.inr (.inr (.inr hp))))]
    exact c.inverseNegateMatch
  · intro op
    rw [affine_multiply_agrees e,raw _ (c.multiplyPoolValid op) (by cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide)
      (fun _ hp => .inr (.inl ⟨op,(affine_multiply_agrees e op).symm ▸ hp⟩))]
    exact c.multiplyModulus op
  · rw [affine_multiply_agrees e,extraWord _ (c.multiplyPoolValid .multiply) (by change 56 ≤ 56; decide)
      (fun _ hp => .inr (.inl ⟨.multiply,(affine_multiply_agrees e .multiply).symm ▸ hp⟩))]
    exact c.multiplyInverse
  · intro op
    rw [affine_square_agrees e,raw _ (c.squarePoolValid op) (by cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide)
      (fun _ hp => .inr (.inr ⟨op,(affine_square_agrees e op).symm ▸ hp⟩))]
    exact c.squareModulus op
  · rw [affine_square_agrees e,extraWord _ (c.squarePoolValid .multiply) (by change 56 ≤ 56; decide)
      (fun _ hp => .inr (.inr ⟨.multiply,(affine_square_agrees e .multiply).symm ▸ hp⟩))]
    exact c.squareInverse

end Crypto.BlsPsi2.X86_64.ADX
