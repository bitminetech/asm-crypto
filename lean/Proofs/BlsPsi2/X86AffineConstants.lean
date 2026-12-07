import Proofs.BlsPsi2.X86AffineRights

namespace Crypto.BlsPsi2.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.BlsFp2SignBit.X86_64 (childAuthority)

private theorem affine_constant_bytes {base : Val} {c : Invocation base} {s : Cpu}
    (e : AffineEntry c s) (p : Val)
    (held : Crypto.BlsG2Affine.X86_64.constants s p) :
    (byteView s.mem).cells p = (byteView c.cpu.mem).cells p := by
  have owned := affine_const_member e p held
  have out : ¬(frame c.cpu).Contains p := fun h => c.separated p (.inr h) (.inr (.inl owned))
  exact congrArg (fun b => some (none,b)) (e.unchanged p out)

structure AffineConstants {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  exponent : (readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.exponentArea
    (Crypto.BlsG2Affine.X86_64.inverseBase s)).base).value = EthLib.Cryptography.Bls.Fp.modulus-2
  one : (readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.oneArea
    (Crypto.BlsG2Affine.X86_64.inverseBase s)).base).value = Crypto.BlsFpPow.montgomeryOne
  pool : readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.pool
    (Crypto.BlsG2Affine.X86_64.inverseBase s)).base = modulusWords
  inverse : s.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool
    (Crypto.BlsG2Affine.X86_64.inverseBase s)).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem affine_constants_match {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s) :
    AffineConstants c s := by
  let addr := affineInverseBase base c.cpu
  have h : Crypto.BlsG2Affine.X86_64.inverseBase s = addr := affine_inverse_address e
  have raw (r : Region) (valid : r.Valid) (fit : 48 ≤ r.bytes)
      (hold : ∀ p, r.Contains p → Crypto.BlsFp2Inverse.X86_64.constants addr p) :
      readLimbs s.mem r.base = readLimbs c.cpu.mem r.base := by
    rw [limbs_view,limbs_view]
    have equal : ReadSame (byteView s.mem) (byteView c.cpu.mem) r := by
      intro p hp
      apply affine_constant_bytes e p
      unfold Crypto.BlsG2Affine.X86_64.constants
      rw [h]
      exact hold p hp
    exact equal.limbs valid fit
  have extra : ReadSame (byteView s.mem) (byteView c.cpu.mem) (Crypto.BlsFp2Inverse.X86_64.pool addr) := by
    intro p hp
    apply affine_constant_bytes e p
    unfold Crypto.BlsG2Affine.X86_64.constants
    rw [h]
    exact .inr (.inr hp)
  constructor
  · rw [h,raw _ c.exponentValid (by change 48 ≤ 48; decide) (fun p hp => .inl hp)]
    exact c.exponentMatch
  · rw [h,raw _ c.affineOneValid (by change 48 ≤ 48; decide) (fun p hp => .inr (.inl hp))]
    exact c.affineOneMatch
  · rw [h,raw _ c.affinePoolValid (by change 48 ≤ 56; decide) (fun p hp => .inr (.inr hp))]
    exact c.affinePoolMatch
  · rw [h,byteView_read64,show 48#64 = BitVec.ofNat 64 48 from rfl,
      extra.word c.affinePoolValid 48 (by change 56 ≤ 56; decide),← byteView_read64]
    exact c.affineInverseMatch

end Crypto.BlsPsi2.X86_64
