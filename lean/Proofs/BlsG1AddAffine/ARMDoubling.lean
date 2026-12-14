import Proofs.BlsG1AddAffine.ARMStart
import Proofs.BlsG1Double.ARMStandardSerial
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.BlsFp12Mul.ARMViewReplay

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1AddAffine.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.BlsG1Double (Operation pointRegion)
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_mem view_sp view_pc view_live view_scoped
  restrict_byte_read restrict_byte_write code_view)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)

private abbrev D := BlsG1Double.Standard.ARM64.Image

def doubleImage : D → Image
  | .wrapper => .double
  | .add => .add
  | .sub => .sub
  | .mul => .mul

def doubleBase (base : Word) : Word := base + BitVec.ofInt 64 arm64DoubleDelta

theorem double_image (base : Word) (i : D) :
    (doubleImage i).program base = i.program (doubleBase base) := by
  cases i <;> simp only [doubleImage, doubleBase, Image.program, BlsG1Double.Standard.ARM64.Image.program,
    arm64DoubleDelta, arm64AddDelta,
    arm64SubDelta, arm64MulDelta,
    Crypto.BlsG1Double.StandardImage.arm64AddDelta, Crypto.BlsG1Double.StandardImage.arm64SubDelta,
    Crypto.BlsG1Double.StandardImage.arm64MulDelta, BitVec.add_assoc] <;> rfl

theorem double_region (base : Word) (i : D) :
    imageRegion base (doubleImage i) = BlsG1Double.Standard.ARM64.imageRegion (doubleBase base) i := by
  cases i <;> simp only [imageRegion, doubleImage, doubleBase, BlsG1Double.Standard.ARM64.imageRegion,
    arm64DoubleDelta, arm64AddDelta,
    arm64SubDelta, arm64MulDelta,
    Crypto.BlsG1Double.StandardImage.arm64AddDelta, Crypto.BlsG1Double.StandardImage.arm64SubDelta,
    Crypto.BlsG1Double.StandardImage.arm64MulDelta, BitVec.add_assoc] <;> rfl

theorem double_pool (base : Word) (op : BlsG1Double.Operation) :
    BlsG1Double.Standard.ARM64.constantPool (doubleBase base) op = constantPool base op := by
  cases op <;> simp [BlsG1Double.Standard.ARM64.constantPool, constantPool, doubleBase, arm64DoubleDelta, BitVec.add_assoc] <;> rfl

theorem lift_double {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (path : BlsG1Double.Standard.ARM64.LinkedExecution (doubleBase base) s events t) :
    Crypto.ARM64.Linked.LinkedExecution (fun i : Image => i.program base) s events t := by
  induction path with
  | nil s live => exact .nil _ live
  | @step _ _ op routine _ allowed running site fetched _ ih =>
    have grant : Crypto.ARM64.Linked.Operation op := by
      cases allowed with
      | localStep ok => exact .localStep ok
      | call d => exact .call d
    apply Crypto.ARM64.Linked.LinkedExecution.step (routine := doubleImage routine) grant running
    · simpa only [double_image] using site
    · simpa only [double_image] using fetched
    · exact ih

structure AtDouble (base : Word) (initial s : Arm64.State) : Prop where
  pointers : Pointers (layout initial) s
  live : s.status = .Running
  loaded : ImagesLoaded base s
  context : Context base initial s
  canonical : ∀ j, inputValue (layout initial) s.mem false j < Crypto.BlsFpNeg.modulus
  pc : s.pc = doubleBase base
  src : s.readReg64 .x0 = (layout initial).first
  dst : s.readReg64 .x1 = (layout initial).destination
  lr : s.readReg64 .lr = base + 452#64

def nestedScope (base : Word) (s : Arm64.State) : BorrowScope :=
  BlsG1Double.Standard.ARM64.scopeAt (doubleBase base) s

theorem double_path {base : Word} {a : Arm64.State}
    (c : BlsG1Double.Standard.ARM64.Invocation (doubleBase base))
    (seen : c.cpu = view (nestedScope base a) a) :
    ∃ out events, Crypto.ARM64.Linked.LinkedExecution (fun i : Image => i.program base) a events out ∧
      ∃ restricted, BlsG1Double.Standard.ARM64.Transcript (doubleBase base) c.cpu restricted events ∧
        BlsG1Double.Standard.ARM64.SerialResult c restricted ∧ restricted = view (nestedScope base a) out ∧
        ∀ p, ¬(nestedScope base a).exclusive p → out.mem.cells p = a.mem.cells p := by
  obtain ⟨out, events, path, transcript, result⟩ := BlsG1Double.Standard.ARM64.serial c
  obtain ⟨actual, run, viewOut, frame⟩ :=
    Crypto.BlsFp12Mul.ARM64.restore_linked_path (lift_double path) a seen
  exact ⟨actual, events, run, out, transcript, result, viewOut, frame⟩


theorem double_stack {base : Word} {i s : Arm64.State} (r : AtDouble base i s) :
    BlsG1Double.Standard.ARM64.stackRegion s = slice (stackRegion i) 0 608 := by
  change (⟨s.sp - 608#64, 608⟩ : Region) = ⟨(i.sp - 1328#64) + BitVec.ofNat 64 0, 608⟩
  rw [r.pointers.work, BitVec.add_zero]
  change (⟨i.sp - 720#64 - 608#64, 608⟩ : Region) = ⟨i.sp - 1328#64, 608⟩
  rw [BitVec.sub_sub]
  rfl

theorem double_output {base : Word} {i s : Arm64.State} (r : AtDouble base i s) :
    pointRegion (BlsG1Double.Standard.ARM64.layout s).destination = pointRegion (layout i).destination := by
  change (⟨s.readReg64 .x1, 144⟩ : Region) = _
  rw [r.dst]
  rfl

theorem double_source {base : Word} {i s : Arm64.State} (r : AtDouble base i s) :
    (BlsG1Double.Standard.ARM64.layout s).source = source (layout i) false :=
  r.src

private theorem held_source (base : Word) (s : Arm64.State) (p : Word)
    (hit : (pointRegion (BlsG1Double.Standard.ARM64.layout s).source).Contains p) :
    (nestedScope base s).protected p := by
  by_cases overlap : (pointRegion (BlsG1Double.Standard.ARM64.layout s).destination).Contains p
  · exact .inr (.inl overlap)
  · exact .inl (.inr (.inr ⟨hit, overlap⟩))

private theorem held_image (base : Word) (s : Arm64.State) (image : D) (p : Word)
    (hit : (BlsG1Double.Standard.ARM64.imageRegion (doubleBase base) image).Contains p) :
    (nestedScope base s).protected p := .inl (.inl ⟨image, hit⟩)

private theorem held_pool (base : Word) (s : Arm64.State) (op : BlsG1Double.Operation) (p : Word)
    (hit : (BlsG1Double.Standard.ARM64.constantPool (doubleBase base) op).Contains p) :
    (nestedScope base s).protected p := .inl (.inr (.inl ⟨op, hit⟩))

theorem image_base (base : Word) (image : D) :
    (image.program (doubleBase base)).base =
      (BlsG1Double.Standard.ARM64.imageRegion (doubleBase base) image).base := by
  cases image <;> rfl

theorem image_extent (base : Word) (image : D) :
    (image.program (doubleBase base)).code.length ≤
      (BlsG1Double.Standard.ARM64.imageRegion (doubleBase base) image).bytes := by
  have length : (image.program (doubleBase base)).code =
      (image.program 0#64).code := by
    cases image <;> simp only [BlsG1Double.Standard.ARM64.Image.program, Crypto.Poly1305.ARM64.routineImage,
      BlsFpAdd.ARM64.Standard.program, BlsFpSub.ARM64.Standard.program, BlsFpMul.ARM64.StandardPublic.program, HMACSHA256.ARM64.programAt]
  have bytes : (BlsG1Double.Standard.ARM64.imageRegion (doubleBase base) image).bytes =
      (BlsG1Double.Standard.ARM64.imageRegion 0#64 image).bytes := by
    cases image <;> simp only [BlsG1Double.Standard.ARM64.imageRegion, BlsFpAdd.ARM64.Standard.imageRegion,
      BlsFpSub.ARM64.Standard.imageRegion, BlsFpMul.ARM64.StandardCall.imageRegion]
  rw [length, bytes]
  cases image <;> decide +kernel

theorem readWords_restricted (sc : BorrowScope) (m : Arm64.Memory) (p : Word) :
    BlsFpNeg.ARM64.readWords (restrictMem sc m) p = BlsFpNeg.ARM64.readWords m p := by
  simp [BlsFpNeg.ARM64.readWords, restricted_read64]

noncomputable def doubleInvocation {base : Word} (parent : Invocation base) {s : Arm64.State}
    (r : AtDouble base parent.cpu s) : BlsG1Double.Standard.ARM64.Invocation (doubleBase base) := by
  let small := view (nestedScope base s) s
  have st : BlsG1Double.Standard.ARM64.stackRegion small = BlsG1Double.Standard.ARM64.stackRegion s := rfl
  have src : (BlsG1Double.Standard.ARM64.layout small).source = source (layout parent.cpu) false := by
    change (view (nestedScope base s) s).readReg64 .x0 = (layout parent.cpu).first
    rw [view_reg, r.src]
  have dst : (BlsG1Double.Standard.ARM64.layout small).destination =
      (BlsG1Double.Standard.ARM64.layout s).destination := by
    change (view (nestedScope base s) s).readReg64 .x1 = s.readReg64 .x1
    exact view_reg _ _ _
  have stValid : (BlsG1Double.Standard.ARM64.stackRegion s).Valid := by
    rw [double_stack r]
    exact slice_valid _ _ _ parent.stackValid (by change _ ≤ 1328; decide) (by decide)
  have stInside (p : Word) (h : (BlsG1Double.Standard.ARM64.stackRegion s).Contains p) :
      (stackRegion parent.cpu).Contains p := by
    rw [double_stack r] at h
    exact slice_inside _ _ _ parent.stackValid (by change _ ≤ 1328; decide) (by decide) p h
  have dstParent : pointRegion (BlsG1Double.Standard.ARM64.layout small).destination =
      pointRegion (layout parent.cpu).destination := by rw [dst, double_output r]
  have half : ∀ p, (BlsG1Double.Standard.ARM64.stackRegion s).Contains p →
      (nestedScope base s).exclusive p := fun _ h => .inr h
  have imageValid (image : D) : (BlsG1Double.Standard.ARM64.imageRegion (doubleBase base) image).Valid :=
    double_region base image ▸ parent.codeValid (doubleImage image)
  refine {
    cpu := small, pc := r.pc, live := r.live, codeValid := imageValid,
    poolValid := fun op => double_pool base op ▸ parent.poolValid op,
    stackValid := st ▸ stValid, sourceValid := src ▸ parent.sourceValid false,
    outputValid := dstParent ▸ parent.outputValid, permissions := view_scoped _ _,
    code := ?_, aliases := ?_, stackSource := ?_, stackOutput := ?_, stackPool := ?_,
    stackCode := ?_, outPool := ?_, outCode := ?_, readSource := ?_, readPool := ?_,
    readStack := ?_, writeStack := ?_, writeOutput := ?_, aligned := ?_,
    alignedReturn := ?_, alignedSource := src ▸ parent.alignedSource false,
    alignedOutput := ?_, canonical := ?_, modulusMatches := ?_, inverseMatches := ?_ }
  · intro image
    apply code_view
    · rw [← double_image]
      exact r.loaded (doubleImage image)
    · intro j fits
      rw [image_base]
      apply held_image
      refine caller_region_contains_offset _ (imageValid image) j ?_
      exact lt_of_lt_of_le fits (image_extent base image)
  · change (BlsG1Double.Standard.ARM64.layout small).destination = (BlsG1Double.Standard.ARM64.layout small).source ∨ _
    have a : (BlsG1Double.Standard.ARM64.layout small).destination = (layout parent.cpu).destination := dst.trans r.dst
    rw [a, src]
    exact parent.aliases
  · rw [st, src]
    intro p hit
    exact parent.stackSource false p ⟨stInside p hit.1, hit.2⟩
  · rw [st, dstParent]
    intro p hit
    exact parent.stackOutput p ⟨stInside p hit.1, hit.2⟩
  · intro op
    rw [st, double_pool]
    intro p hit
    exact parent.stackPool op p ⟨stInside p hit.1, hit.2⟩
  · intro image
    rw [st, ← double_region]
    intro p hit
    exact parent.stackCode _ p ⟨stInside p hit.1, hit.2⟩
  · intro op
    rw [dstParent, double_pool]
    exact parent.outPool op
  · intro image
    rw [dstParent, ← double_region]
    exact parent.outCode _
  · intro p hit
    apply restrict_byte_read (held_source base s p hit)
    apply r.context.readable
    apply parent.readSource false p
    change (pointRegion (source (layout parent.cpu) false)).Contains p
    rwa [src] at hit
  · intro op p hit
    apply restrict_byte_read (held_pool base s op p hit)
    apply r.context.readable
    exact parent.readPool op p (double_pool base op ▸ hit)
  · intro p hit
    apply restrict_byte_read (.inr (half p hit))
    exact r.context.readable _ _ (parent.readStack p (stInside p hit))
  · intro p hit
    apply restrict_byte_write (half p hit)
    exact r.context.writable _ _ (parent.writeStack p (stInside p hit))
  · intro p hit
    apply restrict_byte_write (sc := nestedScope base s) (Or.inl hit)
    exact r.context.writable _ _ (parent.writeOutput p (double_output r ▸ hit))
  · change ((s.sp &&& 15#64) == 0#64) = true
    rw [r.pointers.work]
    exact beq_iff_eq.mpr (aligned_sub _ 720#64 (beq_iff_eq.mp parent.aligned) (by decide))
  · rw [view_reg, r.lr]
    have e := Crypto.ARM64.Imported.codeLoaded_iff.mp (parent.code .wrapper)
    have align : base.toNat % 4 = 0 := e.1
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, align]
    decide
  · rw [dst]
    change (s.readReg64 .x1).toNat % 8 = 0
    rw [r.dst]
    exact parent.alignedOutput
  · intro j
    unfold BlsG1Double.inputValue BlsFp2Mul.fieldValue
    rw [view_mem, readWords_restricted]
    change (BlsFpNeg.ARM64.readWords s.mem ((BlsG1Double.Standard.ARM64.layout small).source +
      BitVec.ofNat 64 (48*j.val))).value < _
    rw [src]
    exact r.canonical j
  · intro op
    rw [view_mem, readWords_restricted, double_pool]
    exact r.context.modulus op
  · rw [view_mem, restricted_read64, double_pool]
    exact r.context.inverse

end Crypto.BlsG1AddAffine.ARM64
