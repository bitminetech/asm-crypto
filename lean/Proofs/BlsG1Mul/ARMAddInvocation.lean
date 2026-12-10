import Proofs.BlsG1Mul.ARMDoubleInvocation

set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1Mul.ARM64

open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_scoped restrict_byte_read restrict_byte_write code_view)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)

def addScope (base : Word) (s : State) : BorrowScope := BlsG1Add.ARM64.scopeAt (addBase base) s

theorem add_extent (base : Word) (image : BlsG1Add.ARM64.Image) :
    (image.program (addBase base)).code.length ≤ (BlsG1Add.ARM64.imageRegion (addBase base) image).bytes := by
  have length : (image.program (addBase base)).code = (image.program 0#64).code := by
    cases image <;> simp only [BlsG1Add.ARM64.Image.program,BlsG1Double.ARM64.program,BlsG1Add.ARM64.program,
      BlsG1Add.ARM64.selectProgram,Crypto.Poly1305.ARM64.routineImage,
      BlsFpAdd.ARM64.program,BlsFpSub.ARM64.program,BlsFpMul.ARM64.image,HMACSHA256.ARM64.programAt]
  have bytes : (BlsG1Add.ARM64.imageRegion (addBase base) image).bytes =
      (BlsG1Add.ARM64.imageRegion 0#64 image).bytes := by
    cases image <;> simp only [BlsG1Add.ARM64.imageRegion,BlsFpAdd.ARM64.imageRegion,
      BlsFpSub.ARM64.imageRegion,BlsFpMul.ARM64.imageRegion]
  rw [length,bytes]
  cases image <;> decide +kernel

structure AddCode (base : Word) (s : State) : Prop where
  loaded : BlsG1Add.ARM64.ImagesLoaded (addBase base) s
  valid : ∀ image, (BlsG1Add.ARM64.imageRegion (addBase base) image).Valid
  poolValid : (BlsG1Add.ARM64.constantPool (addBase base)).Valid
  oneValid : (BlsG1Add.ARM64.onePool (addBase base)).Valid
  away : ∀ image, (activeStack s).Disjoint (BlsG1Add.ARM64.imageRegion (addBase base) image)
  poolAway : (activeStack s).Disjoint (BlsG1Add.ARM64.constantPool (addBase base))
  oneAway : (activeStack s).Disjoint (BlsG1Add.ARM64.onePool (addBase base))
  poolRead : ∀ p, (BlsG1Add.ARM64.constantPool (addBase base)).Contains p → s.mem.canRead p 1 = true
  oneRead : ∀ p, (BlsG1Add.ARM64.onePool (addBase base)).Contains p → s.mem.canRead p 1 = true
  modulus : BlsFpNeg.ARM64.readWords s.mem (BlsG1Add.ARM64.constantPool (addBase base)).base =
    BlsFpNeg.modulusWords
  one : (BlsFpNeg.ARM64.readWords s.mem (BlsG1Add.ARM64.onePool (addBase base)).base).value =
    2^384 % BlsFpNeg.modulus
  inverse : s.mem.read64 ((BlsG1Add.ARM64.constantPool (addBase base)).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse

private theorem words_view (sc : BorrowScope) (m : Arm64.Memory) (p : Word) :
    BlsFpNeg.ARM64.readWords (restrictMem sc m) p = BlsFpNeg.ARM64.readWords m p := by
  simp only [BlsFpNeg.ARM64.readWords,restricted_read64]

noncomputable def addInvocation {base : Word} {before s : State}
    (entry : Prepared .add base before s) (live : s.status = .Running)
    (alignedReturn : (s.readReg64 .lr).toNat % 4 = 0)
    (code : AddCode base s) (work : Workspace s)
    (canonical : ∀ second i, BlsG1Add.inputValue (BlsG1Add.ARM64.layout s) s.mem second i < BlsFpNeg.modulus) :
    BlsG1Add.ARM64.Invocation (addBase base) := by
  let small := view (addScope base s) s
  have src0 : BlsG1Add.source (BlsG1Add.ARM64.layout small) false = s.sp := entry.first.trans entry.stack.symm
  have src1 : BlsG1Add.source (BlsG1Add.ARM64.layout small) true = s.sp+144#64 := by
    have input : s.readReg64 .x1 = before.sp+144#64 := entry.second
    exact input.trans (congrArg (·+144#64) entry.stack.symm)
  have dst : (BlsG1Add.ARM64.layout small).destination = s.sp := (entry.result (by decide)).trans entry.stack.symm
  have relation (second : Bool) : (BlsG1Add.source (BlsG1Add.ARM64.layout small) second) =
      (BlsG1Add.source (BlsG1Add.ARM64.layout s) second) := rfl
  have stack : BlsG1Add.ARM64.stackRegion small = BlsG1Add.ARM64.stackRegion s := rfl
  have stackValid : (BlsG1Add.ARM64.stackRegion s).Valid := by
    rw [child_add_stack]
    exact slice_valid _ _ _ work.valid (by change _ ≤ 1712; decide) (by decide)
  have stackInside (p : Word) (h : (BlsG1Add.ARM64.stackRegion s).Contains p) : (activeStack s).Contains p := by
    rw [child_add_stack] at h
    exact slice_inside _ _ _ work.valid (by change _ ≤ 1712; decide) (by decide) p h
  have pointInside (p : Word) (h : (accRegion s).Contains p) : (activeStack s).Contains p := by
    rw [acc_slice] at h
    exact slice_inside _ _ _ work.valid (by change _ ≤ 1712; decide) (by decide) p h
  have savedInside (p : Word) (h : (savedRegion s).Contains p) : (activeStack s).Contains p := by
    rw [saved_slice] at h
    exact slice_inside _ _ _ work.valid (by change _ ≤ 1712; decide) (by decide) p h
  have apart : (pointRegion s.sp).Disjoint (pointRegion (s.sp+144#64)) := by
    change (accRegion s).Disjoint (savedRegion s)
    rw [acc_slice, saved_slice]
    exact slices_disjoint _ _ _ _ _ work.valid (by decide) (by change _ ≤ 1712; decide) (by decide) (by decide)
  have shape := scalar_child_slots s work.valid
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
    alignedSource := ?_, alignedOutput := dst ▸ work.pointAligned, canonical := ?_,
    modulusMatches := ?_, oneMatches := ?_, inverseMatches := ?_, permissions := view_scoped _ _ }
  · intro image
    apply code_view (code.loaded image)
    intro offset inside
    change (addScope base s).protected _
    rw [show (image.program (addBase base)).base =
      (BlsG1Add.ARM64.imageRegion (addBase base) image).base by cases image <;> rfl]
    exact .inl (.inl ⟨image,caller_region_contains_offset _ (code.valid image) offset
      (lt_of_lt_of_le inside (add_extent base image))⟩)
  · intro second
    cases second
    · rw [src0]; exact shape.1
    · rw [src1]; exact shape.2.1
  · rw [dst]; exact shape.1
  · intro second
    cases second
    · exact .inl (dst.trans src0.symm)
    · exact .inr (by rw [dst,src1]; exact apart)
  · intro second; cases second
    · rw [stack,src0]; exact shape.2.2.2.2.1
    · rw [stack,src1]; exact shape.2.2.2.2.2
  · rw [stack,dst]; exact shape.2.2.2.2.1
  · rw [stack]; exact fun p h => code.poolAway p ⟨stackInside p h.1,h.2⟩
  · rw [stack]; exact fun p h => code.oneAway p ⟨stackInside p h.1,h.2⟩
  · intro image; rw [stack]; exact fun p h => code.away image p ⟨stackInside p h.1,h.2⟩
  · rw [dst]; exact fun p h => code.poolAway p ⟨pointInside p h.1,h.2⟩
  · rw [dst]; exact fun p h => code.oneAway p ⟨pointInside p h.1,h.2⟩
  · intro image; rw [dst]; exact fun p h => code.away image p ⟨pointInside p h.1,h.2⟩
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
  · intro p hit
    exact restrict_byte_read (sc := addScope base s) (.inl (.inr (.inl hit))) (code.poolRead p hit)
  · intro p hit
    exact restrict_byte_read (sc := addScope base s) (.inl (.inr (.inr (.inl hit)))) (code.oneRead p hit)
  · intro p hit
    rw [stack] at hit
    exact restrict_byte_read (sc := addScope base s) (.inr (.inr hit)) (work.read p (stackInside p hit))
  · intro p hit
    rw [stack] at hit
    exact restrict_byte_write (sc := addScope base s) (.inr hit) (work.write p (stackInside p hit))
  · intro p hit
    have inside : (accRegion s).Contains p := by rwa [dst] at hit
    exact restrict_byte_write (sc := addScope base s) (.inl hit) (work.write p (pointInside p inside))
  · intro second; cases second
    · rw [src0]; exact work.pointAligned
    · rw [src1]; exact srcAligned
  · intro second i
    unfold BlsG1Add.inputValue BlsFp2Mul.fieldValue
    rw [view_mem,words_view]
    exact canonical second i
  · simpa only [small,view_mem,words_view] using code.modulus
  · simpa only [small,view_mem,words_view] using code.one
  · simpa only [small,view_mem,restricted_read64] using code.inverse


#print axioms addInvocation
end Crypto.BlsG1Mul.ARM64
