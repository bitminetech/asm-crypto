import Proofs.BlsPsi2.X86ADXScaleGeometry

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXScaleValues : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)

structure ScaleValues {base : Val} (c : Invocation base) (t : Cpu) : Prop where
  scalar : (readWords (byteView t.mem) (scalarArea base).base).value = Crypto.BlsPsi2.scalar
  pool : readWords (byteView t.mem) (scalePool base c.cpu).base = modulusWords
  inverse : t.mem.readSize .q ((scalePool base c.cpu).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  input : (Crypto.BlsFp2MulFp.X86_64.readCoefficients t.mem (scratch c.cpu).base).canonical

private theorem scale_constant_cells {base : Val} {c : Invocation base} {s t : Cpu}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s) (e : ScaleEntry c s t)
    (p : Val) (held : constantMember base c.cpu p) :
    (byteView t.mem).cells p = (byteView c.cpu.mem).cells p := by
  have safe : ¬(frame c.cpu).Contains p := fun h => c.separated p (.inr h) (.inr (.inl held))
  have affineAway : ¬(affineFrame c.cpu).Contains p := fun h => safe (affine_spill_inside c p h)
  have xyAway : ¬(scratch c.cpu).Contains p := fun h => safe (scratch_inside c p h)
  have slotAway : ¬(callSlot c.cpu).Contains p := fun h => safe (callSlot_inside c p h)
  have unchanged : t.mem.read p = c.cpu.mem.read p :=
    (e.outside p slotAway).trans ((affine_preserves prior p affineAway xyAway).trans
      ((affine_entry c).unchanged p safe))
  exact congrArg (fun b => some (none,b)) unchanged

private theorem affine_x_reduced (p : Crypto.BlsG2Neg.Point) :
    Crypto.BlsFp6Mul.reduced (Crypto.BlsG2Affine.reference p).1 := by
  unfold Crypto.BlsG2Affine.reference
  let x := (Crypto.BlsG2Affine.decode p).toAffine.1
  exact ⟨x.c0.lt,x.c1.lt⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem scale_values {base : Val} {c : Invocation base} {s t : Cpu}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s) (e : ScaleEntry c s t) :
    ScaleValues c t := by
  have scalarMatch : ReadSame (byteView t.mem) (byteView c.cpu.mem) (scalarArea base) :=
    fun p hp => scale_constant_cells prior e p (.inl hp)
  have poolMatch : ReadSame (byteView t.mem) (byteView c.cpu.mem) (scalePool base c.cpu) :=
    fun p hp => scale_constant_cells prior e p (.inr (.inr (.inl hp)))
  constructor
  · have limbs := scalarMatch.limbs c.scalarValid (by change 48 ≤ 48; decide)
    change readWords (byteView t.mem) (scalarArea base).base = readWords (byteView c.cpu.mem) (scalarArea base).base at limbs
    rw [limbs]
    exact (congrArg Words.value (limbs_view _ _)).symm.trans c.scalarValue
  · have limbs := poolMatch.limbs c.scalePoolValid (by change 48 ≤ 56; decide)
    change readWords (byteView t.mem) (scalePool base c.cpu).base = readWords (byteView c.cpu.mem) (scalePool base c.cpu).base at limbs
    rw [limbs]
    exact (limbs_view _ _).symm.trans c.scaleModulus
  · rw [byteView_read64,show 48#64 = BitVec.ofNat 64 48 from rfl,
      poolMatch.word c.scalePoolValid 48 (by change 56 ≤ 56; decide),← byteView_read64]
    exact c.scaleInverse
  · have left := congrArg Prod.fst prior.value
    have address : (Crypto.BlsG2Affine.X86_64.layout (affineCall c).cpu).outputBase = (scratch c.cpu).base :=
      (affine_entry c).output
    change ((Crypto.BlsFpMul.X86_64.readLimbs s.mem
      ((Crypto.BlsG2Affine.X86_64.layout (affineCall c).cpu).outputBase+0#64)).value,
      (Crypto.BlsFpMul.X86_64.readLimbs s.mem
        ((Crypto.BlsG2Affine.X86_64.layout (affineCall c).cpu).outputBase+0#64+48#64)).value) = _ at left
    rw [address,BitVec.add_zero,limbs_view,limbs_view] at left
    have xyShape : xyArea (scratch c.cpu).base = scratch c.cpu := by rw [scratch_shape]; rfl
    have xyValid : (scratch c.cpu).Valid := Crypto.HMACSHA256.regionSlice_valid _ _ _ (frame_valid c)
      (by change 1520+192 ≤ 1768; decide)
    have available : (Crypto.BlsFp6Neg.fp2Region (scratch c.cpu).base).Valid := by
      have valid := affine_valid (xyShape.symm ▸ xyValid) 0
      change (⟨(scratch c.cpu).base+0#64,96⟩ : Region).Valid at valid
      rw [BitVec.add_zero] at valid
      exact valid
    have same : Crypto.BlsFp6Neg.readFp2 (byteView t.mem) (scratch c.cpu).base =
        Crypto.BlsFp6Neg.readFp2 (byteView s.mem) (scratch c.cpu).base := by
      apply Crypto.BlsFp6Neg.fp2_bytes_agree _ _ available
      intro p hp
      have inside : (scratch c.cpu).Contains p := by
        have e0 : xyArea (scratch c.cpu).base = scratch c.cpu := by rw [scratch_shape]; rfl
        have valid : (scratch c.cpu).Valid := Crypto.HMACSHA256.regionSlice_valid _ _ _ (frame_valid c)
          (by change 1520+192 ≤ 1768; decide)
        rw [← e0]
        apply affine_inside (e0.symm ▸ valid) 0 p
        change (⟨(scratch c.cpu).base+0#64,96⟩ : Region).Contains p
        rw [BitVec.add_zero]
        exact hp
      exact congrArg (fun b => some (none,b)) (e.outside p (fun h => scratch_callSlot c p ⟨h,inside⟩))
    change Crypto.BlsFp6Mul.reduced (Crypto.BlsFp6Neg.readFp2 (byteView t.mem) (scratch c.cpu).base).values
    rw [same]
    change Crypto.BlsFp6Mul.reduced ((readWords (byteView s.mem) (scratch c.cpu).base).value,
      (readWords (byteView s.mem) ((scratch c.cpu).base+48#64)).value)
    rw [left]
    exact affine_x_reduced _

end Crypto.BlsPsi2.X86_64.ADX
