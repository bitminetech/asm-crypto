import Proofs.BlsG1Mul.ARMStandardAddInvocation

set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1Mul.ARM64.Standard

open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_scoped restrict_byte_read restrict_byte_write code_view)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)

private theorem finish_words_view (sc : BorrowScope) (m : Arm64.Memory) (p : Word) :
    BlsFpNeg.ARM64.readWords (restrictMem sc m) p = BlsFpNeg.ARM64.readWords m p := by
  simp only [BlsFpNeg.ARM64.readWords,restricted_read64]

structure FinishOutput (base : Word) (s : State) : Prop where
  valid : (pointRegion (s.readReg64 .x2)).Valid
  away : (activeStack s).Disjoint (pointRegion (s.readReg64 .x2))
  poolAway : ∀ op, (pointRegion (s.readReg64 .x2)).Disjoint (BlsG1Add.Standard.ARM64.constantPool (addBase base) op)
  oneAway : (pointRegion (s.readReg64 .x2)).Disjoint (BlsG1Add.Standard.ARM64.onePool (addBase base))
  codeAway : ∀ image, (pointRegion (s.readReg64 .x2)).Disjoint (BlsG1Add.Standard.ARM64.imageRegion (addBase base) image)
  write : ∀ p, (pointRegion (s.readReg64 .x2)).Contains p → s.mem.canWrite p 1 = true
  aligned : (s.readReg64 .x2).toNat % 8 = 0

noncomputable def finishInvocation {base : Word} {before s : State}
    (entry : Prepared .finish base before s) (live : s.status = .Running)
    (alignedReturn : (s.readReg64 .lr).toNat % 4 = 0)
    (code : AddCode base s) (work : Workspace s)
    (output : FinishOutput base s)
    (canonical : ∀ second i, BlsG1Add.inputValue (BlsG1Add.ARM64.layout s) s.mem second i < BlsFpNeg.modulus) :
    BlsG1Add.Standard.ARM64.Invocation (addBase base) := by
  let small := view (addScope base s) s
  have src0 : BlsG1Add.source (BlsG1Add.ARM64.layout small) false = s.sp := by
    have h := entry.first
    simpa [entry.stack] using h
  have src1 : BlsG1Add.source (BlsG1Add.ARM64.layout small) true = s.sp+144#64 := by
    have input : s.readReg64 .x1 = before.sp+144#64 := entry.second
    exact input.trans (congrArg (·+144#64) entry.stack.symm)
  have dst : (BlsG1Add.ARM64.layout small).destination = s.readReg64 .x2 := rfl
  have relation (second : Bool) : (BlsG1Add.source (BlsG1Add.ARM64.layout small) second) =
      (BlsG1Add.source (BlsG1Add.ARM64.layout s) second) := rfl
  have stack : BlsG1Add.Standard.ARM64.stackRegion small = BlsG1Add.Standard.ARM64.stackRegion s := rfl
  have stackValid : (BlsG1Add.Standard.ARM64.stackRegion s).Valid := by
    rw [add_stack_slice]
    exact slice_valid _ _ _ work.valid (by change _ ≤ 1856; decide) (by decide)
  have stackInside (p : Word) (h : (BlsG1Add.Standard.ARM64.stackRegion s).Contains p) : (activeStack s).Contains p := by
    rw [add_stack_slice] at h
    exact slice_inside _ _ _ work.valid (by change _ ≤ 1856; decide) (by decide) p h
  have pointInside (p : Word) (h : (accRegion s).Contains p) : (activeStack s).Contains p := by
    rw [acc_slice] at h
    exact slice_inside _ _ _ work.valid (by change _ ≤ 1856; decide) (by decide) p h
  have savedInside (p : Word) (h : (selectedRegion s).Contains p) : (activeStack s).Contains p := by
    rw [selected_slice] at h
    exact slice_inside _ _ _ work.valid (by change _ ≤ 1856; decide) (by decide) p h
  have apart : (pointRegion s.sp).Disjoint (pointRegion (s.sp+144#64)) := by
    change (accRegion s).Disjoint (selectedRegion s)
    rw [acc_slice, selected_slice]
    exact slices_disjoint _ _ _ _ _ work.valid (by decide) (by change _ ≤ 1856; decide) (by decide) (by decide)
  have shape := workspace_regions s work.valid
  have srcAligned : (s.sp+144#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,work.pointAligned]
    decide
  refine {
    cpu := small, pc := entry.pc, live := live, code := ?_, codeValid := code.valid,
    poolValid := code.poolValid, oneValid := code.oneValid, stackValid := stack ▸ stackValid,
    sourceValid := ?_, outputValid := ?_, aliases := ?_, stackSource := ?_, stackOutput := ?_,
    stackPool := ?_, stackOne := ?_, stackCode := ?_, outPool := ?_, outOne := ?_, outCode := ?_,
    readSource := ?_, readPool := ?_, readOne := ?_, readStack := ?_, writeStack := ?_,
    writeOutput := ?_, aligned := work.aligned, alignedReturn := alignedReturn,
    alignedSource := ?_, alignedOutput := dst ▸ output.aligned, canonical := ?_,
    modulusMatches := ?_, oneMatches := ?_, inverseMatches := ?_, permissions := view_scoped _ _ }
  · intro image
    apply code_view (code.loaded image)
    intro offset inside
    change (addScope base s).protected _
    rw [show (image.program (addBase base)).base =
      (BlsG1Add.Standard.ARM64.imageRegion (addBase base) image).base by cases image <;> rfl]
    exact .inl (.inl ⟨image,caller_region_contains_offset _ (code.valid image) offset
      (lt_of_lt_of_le inside (add_extent base image))⟩)
  · intro second
    cases second
    · rw [src0]; exact shape.1
    · rw [src1]; exact shape.2.1
  · rw [dst]; exact output.valid
  · intro second
    cases second
    · apply Or.inr; rw [dst,src0]
      exact fun p h => output.away p ⟨pointInside p h.2,h.1⟩
    · apply Or.inr; rw [dst,src1]
      exact fun p h => output.away p ⟨savedInside p h.2,h.1⟩
  · intro second; cases second
    · rw [stack,src0]; exact shape.2.2.2.2.2.2.2.2.2.1
    · rw [stack,src1]; exact shape.2.2.2.2.2.2.2.2.2.2.1
  · rw [stack,dst]; exact fun p h => output.away p ⟨stackInside p h.1,h.2⟩
  · intro op; rw [stack]; exact fun p h => code.poolAway op p ⟨stackInside p h.1,h.2⟩
  · rw [stack]; exact fun p h => code.oneAway p ⟨stackInside p h.1,h.2⟩
  · intro image; rw [stack]; exact fun p h => code.away image p ⟨stackInside p h.1,h.2⟩
  · intro op; rw [dst]; exact output.poolAway op
  · rw [dst]; exact output.oneAway
  · intro image; rw [dst]; exact output.codeAway image
  · intro second p hit
    have held : (addScope base s).protected p := by
      by_cases inResult : (pointRegion (BlsG1Add.ARM64.layout s).destination).Contains p
      · exact .inr (.inl inResult)
      · exact .inl (.inr (.inr (.inr ⟨⟨second,relation second ▸ hit⟩,inResult⟩)))
    apply restrict_byte_read (sc := addScope base s) held
    apply work.read
    cases second
    · rw [src0] at hit; exact pointInside p hit
    · rw [src1] at hit; exact savedInside p hit
  · intro op p hit
    exact restrict_byte_read (sc := addScope base s) (.inl (.inr (.inl ⟨op,hit⟩))) (code.poolRead op p hit)
  · intro p hit
    exact restrict_byte_read (sc := addScope base s) (.inl (.inr (.inr (.inl hit)))) (code.oneRead p hit)
  · intro p hit
    rw [stack] at hit
    exact restrict_byte_read (sc := addScope base s) (.inr (.inr hit)) (work.read p (stackInside p hit))
  · intro p hit
    rw [stack] at hit
    exact restrict_byte_write (sc := addScope base s) (.inr hit) (work.write p (stackInside p hit))
  · intro p hit
    exact restrict_byte_write (sc := addScope base s) (.inl hit) (output.write p (by rwa [dst] at hit))
  · intro second; cases second
    · rw [src0]; exact work.pointAligned
    · rw [src1]; exact srcAligned
  · intro second i
    unfold BlsG1Add.inputValue BlsFp2Mul.fieldValue
    rw [view_mem,finish_words_view]
    exact canonical second i
  · intro op; simpa only [small,view_mem,finish_words_view] using code.modulus op
  · simpa only [small,view_mem,finish_words_view] using code.one
  · simpa only [small,view_mem,restricted_read64] using code.inverse


#print axioms finishInvocation
end Crypto.BlsG1Mul.ARM64.Standard
