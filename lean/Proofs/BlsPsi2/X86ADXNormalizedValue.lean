import Proofs.BlsPsi2.X86ADXCoordinate

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXNormalizedValue : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.HMACSHA256 (regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.ARM64.Imported (caller_outside_delta)

private theorem lowZ_valid {base : Val} (c : Invocation base) : (lowZ c.cpu).Valid :=
  regionSlice_valid _ _ _ c.pointValid (by change 192+48 ≤ 288; decide)

private theorem highZ_valid {base : Val} (c : Invocation base) : (highZ c.cpu).Valid :=
  regionSlice_valid _ _ _ c.pointValid (by change 240+48 ≤ 288; decide)

private theorem low_high_apart {base : Val} (c : Invocation base) :
    (lowZ c.cpu).Disjoint (highZ c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ c.pointValid (by decide) (by change 240+48 ≤ 288; decide)

private def zeros : Words := ⟨0,0,0,0,0,0⟩

theorem normalized_value {base : Val} {c : Invocation base} {a : Cpu} {r : AffineResult (affineCall c) a}
    {events : List Event} {route} (o : Outer c a r events route) :
    readCoordinate (byteView (clearedStatus (normalInput base (scaledCPU base a))).mem)
      (temporary (pointArea c.cpu).base).base =
      if finite c.cpu then (montgomeryOne,0) else (0,0) := by
  let s := normalInput base (scaledCPU base a)
  let t := clearedStatus s
  have tail : NormalEnd c s := o.normal
  have oneMem : ReadSame (byteView s.mem) (byteView c.cpu.mem) (oneArea base) := by
    intro p h
    have held : (scope base c.cpu).shared p := .inr (.inl (.inr (.inl h)))
    have safe : ¬(frame c.cpu).Contains p := fun w => c.separated p (.inr w) held
    have noPoint : ¬(pointArea c.cpu).Contains p := fun w => c.separated p (.inl w) held
    have stable := selected_keeps_all o p noPoint (fun w => safe (callSlot_inside c p w))
      (fun w => safe (affine_spill_inside c p w)) (fun w => safe (scratch_inside c p w))
      (fun w => safe (scaleFrame_inside c p w)) (fun w => safe (neg_frame_inside c p w))
    exact stable.trans (congrArg (fun w => some (none,w)) (capture_outside c p safe))
  have valueEq := oneMem.limbs c.oneValid (by change 48 ≤ 48; decide)
  change readWords (byteView s.mem) (oneArea base).base = readWords (byteView c.cpu.mem) (oneArea base).base at valueEq
  have one : (readWords (byteView s.mem) (oneArea base).base).value = montgomeryOne :=
    (congrArg Words.value valueEq).trans ((congrArg Words.value (limbs_view _ _)).symm.trans c.oneValue)
  let want := if finite c.cpu then readWords (byteView s.mem) (oneArea base).base else zeros
  have word (i : Fin 6) :
      (byteView s.mem).read64 ((oneArea base).base+BitVec.ofNat 64 (8 * i.val)) &&& finiteMask (finite c.cpu) =
        nthWord want i.val := by
    rw [read_words_at,mask_word]
    unfold want
    cases known : finite c.cpu
    · fin_cases i <;> rfl
    · rfl
  have lo : readWords (byteView (maskedOne s).mem) (lowZ c.cpu).base = want := by
    rw [tail.low]
    exact write_read_words _ _ _ _ word
  have same : readWords (byteView t.mem) (lowZ c.cpu).base = want := by
    rw [tail.high]
    apply Eq.trans _ lo
    apply Crypto.BlsFp2Add.ARM64.words_from_read
    intro i
    rw [← read_words_at _ _ i]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    have bit : (lowZ c.cpu).Contains (((lowZ c.cpu).base+BitVec.ofNat 64 (8 * i.val))+BitVec.ofNat 64 j.val) := by
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      apply Crypto.ARM64.Imported.caller_region_contains_offset _ (lowZ_valid c)
      change 8 * i.val + j.val < 48
      have := i.isLt
      have := j.isLt
      omega
    exact writeWords_outside _ _ _ _ _
      (caller_outside_delta _ (highZ_valid c) _ (fun h => low_high_apart c _ ⟨bit,h⟩))
  have hi : readWords (byteView t.mem) (highZ c.cpu).base = zeros := by
    rw [tail.high]
    exact write_read_words _ _ _ _ (fun i => by fin_cases i <;> rfl)
  have bh : (temporary (pointArea c.cpu).base).base+48#64 = (highZ c.cpu).base := by
    change (pointArea c.cpu).base+192#64+48#64 = (pointArea c.cpu).base+240#64
    rw [BitVec.add_assoc]
    rfl
  change ((readWords (byteView t.mem) (lowZ c.cpu).base).value,
    (readWords (byteView t.mem) ((temporary (pointArea c.cpu).base).base+48#64)).value) = _
  rw [same,bh,hi]
  unfold want
  cases b : finite c.cpu
  · rfl
  · simp only [if_true,one]
    rfl

end Crypto.BlsPsi2.X86_64.ADX
