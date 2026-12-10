import Proofs.BlsG1Mul.ARMWorkspace
import Proofs.BlsG1Mul.ARMCalls
import Proofs.BlsFp12Mul.ARMBorrowView

set_option maxRecDepth 15000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1Mul.ARM64

open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_scoped restrict_byte_read restrict_byte_write code_view)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)

def doubleScope (base : Word) (s : State) : BorrowScope := BlsG1Double.ARM64.scopeAt (doubleBase base) s

private theorem readWords_restricted (sc : BorrowScope) (m : Arm64.Memory) (p : Word) :
    BlsFpNeg.ARM64.readWords (restrictMem sc m) p = BlsFpNeg.ARM64.readWords m p := by
  simp only [BlsFpNeg.ARM64.readWords,restricted_read64]

private theorem code_extent (base : Word) (image : BlsG1Double.ARM64.Image) :
    (image.program (doubleBase base)).code.length ≤
      (BlsG1Double.ARM64.imageRegion (doubleBase base) image).bytes := by
  have length : (image.program (doubleBase base)).code = (image.program 0#64).code := by
    cases image <;> simp only [BlsG1Double.ARM64.Image.program,Crypto.Poly1305.ARM64.routineImage,
      BlsFpAdd.ARM64.program,BlsFpSub.ARM64.program,BlsFpMul.ARM64.image,HMACSHA256.ARM64.programAt]
  have bytes : (BlsG1Double.ARM64.imageRegion (doubleBase base) image).bytes =
      (BlsG1Double.ARM64.imageRegion 0#64 image).bytes := by
    cases image <;> simp only [BlsG1Double.ARM64.imageRegion,BlsFpAdd.ARM64.imageRegion,
      BlsFpSub.ARM64.imageRegion,BlsFpMul.ARM64.imageRegion]
  rw [length,bytes]
  cases image <;> decide +kernel

structure DoubleCode (base : Word) (s : State) : Prop where
  loaded : BlsG1Double.ARM64.ImagesLoaded (doubleBase base) s
  valid : ∀ image, (BlsG1Double.ARM64.imageRegion (doubleBase base) image).Valid
  poolValid : (BlsG1Double.ARM64.constantPool (doubleBase base)).Valid
  away : ∀ image, (activeStack s).Disjoint (BlsG1Double.ARM64.imageRegion (doubleBase base) image)
  poolAway : (activeStack s).Disjoint (BlsG1Double.ARM64.constantPool (doubleBase base))
  poolRead : ∀ p, (BlsG1Double.ARM64.constantPool (doubleBase base)).Contains p → s.mem.canRead p 1 = true
  modulus : BlsFpNeg.ARM64.readWords s.mem (BlsG1Double.ARM64.constantPool (doubleBase base)).base =
    BlsFpNeg.modulusWords
  inverse : s.mem.read64 ((BlsG1Double.ARM64.constantPool (doubleBase base)).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse

structure Workspace (s : State) : Prop where
  valid : (activeStack s).Valid
  read : ∀ p, (activeStack s).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (activeStack s).Contains p → s.mem.canWrite p 1 = true
  aligned : s.spAligned = true
  pointAligned : s.sp.toNat % 8 = 0

noncomputable def doubleInvocation {base : Word} {before s : State}
    (entry : Prepared .double base before s) (live : s.status = .Running)
    (alignedReturn : (s.readReg64 .lr).toNat % 4 = 0)
    (code : DoubleCode base s) (work : Workspace s)
    (canonical : ∀ i, BlsG1Double.inputValue (BlsG1Double.ARM64.layout s) s.mem i < BlsFpNeg.modulus) :
    BlsG1Double.ARM64.Invocation (doubleBase base) := by
  let small := view (doubleScope base s) s
  let pool := BlsG1Double.ARM64.constantPool (doubleBase base)
  have source : (BlsG1Double.ARM64.layout s).source = s.sp := by
    have input : s.readReg64 .x1 = before.sp+0#64 := entry.second
    exact (input.trans (BitVec.add_zero _)).trans entry.stack.symm
  have output : (BlsG1Double.ARM64.layout s).destination = s.sp := entry.first.trans entry.stack.symm
  have src : (BlsG1Double.ARM64.layout small).source = s.sp := source
  have dst : (BlsG1Double.ARM64.layout small).destination = s.sp := output
  have stack : BlsG1Double.ARM64.stackRegion small = BlsG1Double.ARM64.stackRegion s := rfl
  have stackValid : (BlsG1Double.ARM64.stackRegion s).Valid := by
    rw [child_double_stack]
    exact slice_valid _ _ _ work.valid (by change _ ≤ 1712; decide) (by decide)
  have stackInside (p : Word) (h : (BlsG1Double.ARM64.stackRegion s).Contains p) :
      (activeStack s).Contains p := by
    rw [child_double_stack] at h
    exact slice_inside _ _ _ work.valid (by change _ ≤ 1712; decide) (by decide) p h
  have pointInside (p : Word) (h : (accRegion s).Contains p) : (activeStack s).Contains p := by
    rw [acc_slice] at h
    exact slice_inside _ _ _ work.valid (by change _ ≤ 1712; decide) (by decide) p h
  have shape := scalar_child_slots s work.valid
  refine {
    cpu := small, pc := entry.pc, live := live, code := ?_,
    codeValid := code.valid, poolValid := code.poolValid, stackValid := stack ▸ stackValid,
    sourceValid := ?_, outputValid := ?_, aliases := .inl (dst.trans src.symm),
    stackSource := ?_, stackOutput := ?_, stackPool := ?_, stackCode := ?_,
    outPool := ?_, outCode := ?_, readSource := ?_, readPool := ?_, readStack := ?_,
    writeStack := ?_, writeOutput := ?_, aligned := work.aligned, alignedReturn := alignedReturn,
    alignedSource := src ▸ work.pointAligned, alignedOutput := dst ▸ work.pointAligned,
    canonical := ?_, modulusMatches := ?_, inverseMatches := ?_, permissions := view_scoped _ _ }
  · intro image
    apply code_view (code.loaded image)
    intro offset inside
    change (doubleScope base s).protected _
    rw [show (image.program (doubleBase base)).base =
      (BlsG1Double.ARM64.imageRegion (doubleBase base) image).base by cases image <;> rfl]
    exact .inl (.inl ⟨image,caller_region_contains_offset _ (code.valid image) offset
      (lt_of_lt_of_le inside (code_extent base image))⟩)
  · rw [src]; exact shape.1
  · rw [dst]; exact shape.1
  · rw [stack,src]; exact shape.2.2.1
  · rw [stack,dst]; exact shape.2.2.1
  · rw [stack]; exact fun p h => code.poolAway p ⟨stackInside p h.1,h.2⟩
  · intro image; rw [stack]; exact fun p h => code.away image p ⟨stackInside p h.1,h.2⟩
  · rw [dst]; exact fun p h => code.poolAway p ⟨pointInside p h.1,h.2⟩
  · intro image; rw [dst]; exact fun p h => code.away image p ⟨pointInside p h.1,h.2⟩
  · intro p hit
    rw [src] at hit
    apply restrict_byte_read (sc := doubleScope base s) (.inr (.inl (by simpa only [output] using hit)))
    exact work.read p (pointInside p hit)
  · intro p hit
    exact restrict_byte_read (sc := doubleScope base s) (.inl (.inr (.inl hit))) (code.poolRead p hit)
  · intro p hit
    rw [stack] at hit
    exact restrict_byte_read (sc := doubleScope base s) (.inr (.inr hit)) (work.read p (stackInside p hit))
  · intro p hit
    rw [stack] at hit
    exact restrict_byte_write (sc := doubleScope base s) (.inr hit) (work.write p (stackInside p hit))
  · intro p hit
    rw [dst] at hit
    exact restrict_byte_write (sc := doubleScope base s) (.inl (by simpa only [output] using hit)) (work.write p (pointInside p hit))
  · intro i
    unfold BlsG1Double.inputValue BlsFp2Mul.fieldValue
    rw [view_mem,readWords_restricted]
    exact canonical i
  · simpa only [small,view_mem,readWords_restricted] using code.modulus
  · simpa only [small,view_mem,restricted_read64] using code.inverse


#print axioms doubleInvocation
end Crypto.BlsG1Mul.ARM64
