import Proofs.BlsG2Add.ARMWindows
import Proofs.BlsG2Double.ARMSerial
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.BlsFp12Mul.ARMViewReplay

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG2Add.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_mem view_sp view_pc view_live view_scoped
  restrict_byte_read restrict_byte_write code_view)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)

private abbrev D := BlsG2Double.ARM64.Image

def doubleRegion (s : Arm64.State) : Region := pointRegion (layout s).work

structure AtDouble (base : Word) (initial s : Arm64.State) : Prop where
  pointers : Pointers (layout initial) s
  live : s.status = .Running
  loaded : ImagesLoaded base s
  context : Context base initial s
  canonical : ∀ j, reduced (inputValue (layout initial) s.mem false j)
  pc : s.pc = doubleBase base
  src : s.readReg64 .x1 = (layout initial).first
  dst : s.readReg64 .x0 = (layout initial).work
  lr : s.readReg64 .lr = base + 828#64

def nestedScope (base : Word) (s : Arm64.State) : BorrowScope :=
  BlsG2Double.ARM64.scopeAt (doubleBase base) s

theorem double_region_slice (s : Arm64.State) : doubleRegion s = slice (stackRegion s) 1440 288 := by
  change Region.mk (s.sp-1152#64) 288 = Region.mk (s.sp-2592#64+1440#64) 288
  apply congrArg (fun p => Region.mk p 288)
  bv_omega

theorem double_stack {base : Word} {i s : Arm64.State} (r : AtDouble base i s) :
    BlsG2Double.ARM64.stackRegion s = slice (stackRegion i) 0 1440 := by
  change Region.mk (s.sp-1440#64) 1440 = Region.mk (i.sp-2592#64+0#64) 1440
  rw [r.pointers.work]
  change Region.mk (i.sp-1152#64-1440#64) 1440 = _
  apply congrArg (fun p => Region.mk p 1440)
  bv_omega

private theorem inside_double {base : Word} (parent : Invocation base) (p : Word) :
    (doubleRegion parent.cpu).Contains p → (stackRegion parent.cpu).Contains p := by
  rw [double_region_slice]
  exact slice_inside _ _ _ parent.stackValid (by change _ ≤ 2592; decide) (by decide) p

private theorem image_base (base : Word) (image : D) :
    (image.program (doubleBase base)).base =
      (BlsG2Double.ARM64.imageRegion (doubleBase base) image).base := by
  cases image <;> rfl

private theorem image_extent (base : Word) (image : D) :
    (image.program (doubleBase base)).code.length ≤
      (BlsG2Double.ARM64.imageRegion (doubleBase base) image).bytes := by
  have length : (image.program (doubleBase base)).code = (image.program 0#64).code := by
    cases image <;> simp only [BlsG2Double.ARM64.Image.program,BlsG2Double.ARM64.squareBase,
      BlsFp2Square.ARM64.Image.program,Crypto.Poly1305.ARM64.routineImage,BlsFp2Add.ARM64.program,
      BlsFp2Sub.ARM64.program,BlsFp2Mul.ARM64.image,BlsFpAdd.ARM64.program,BlsFpSub.ARM64.program,
      BlsFpMul.ARM64.image,Crypto.HMACSHA256.ARM64.programAt] <;> rfl
  have bytes : (BlsG2Double.ARM64.imageRegion (doubleBase base) image).bytes =
      (BlsG2Double.ARM64.imageRegion 0#64 image).bytes := by
    cases image <;> simp only [BlsG2Double.ARM64.imageRegion,BlsFp2Square.ARM64.imageRegion,
      BlsFp2Add.ARM64.imageRegion,BlsFp2Sub.ARM64.imageRegion,BlsFp2Mul.ARM64.codeRegion,
      BlsFpAdd.ARM64.imageRegion,BlsFpSub.ARM64.imageRegion,BlsFpMul.ARM64.imageRegion] <;> rfl
  rw [length,bytes]
  cases image <;> decide +kernel

theorem readWords_restricted (sc : BorrowScope) (m : Arm64.Memory) (p : Word) :
    readWords (restrictMem sc m) p = readWords m p := by
  simp [readWords,restricted_read64]

theorem readFp2_restricted (sc : BorrowScope) (m : Arm64.Memory) (p : Word) :
    readFp2 (restrictMem sc m) p = readFp2 m p := by
  simp [readFp2,readWords_restricted]

theorem double_aligned {base : Word} (parent : Invocation base) : (doubleBase base).toNat % 4 = 0 := by
  have align := (codeLoaded_iff.mp (parent.code .wrapper)).1
  change base.toNat % 4 = 0 at align
  unfold doubleBase
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,align]
  decide

noncomputable def doubleInvocation {base : Word} (parent : Invocation base) {s : Arm64.State}
    (r : AtDouble base parent.cpu s) : BlsG2Double.ARM64.Invocation (doubleBase base) := by
  let sc := nestedScope base s
  let small := view sc s
  have st : BlsG2Double.ARM64.stackRegion small = slice (stackRegion parent.cpu) 0 1440 := by
    change BlsG2Double.ARM64.stackRegion s = _
    exact double_stack r
  have src : (BlsG2Double.ARM64.layout small).source = source (layout parent.cpu) false := r.src
  have dst : (BlsG2Double.ARM64.layout small).destination = (layout parent.cpu).work := r.dst
  have output : pointRegion (BlsG2Double.ARM64.layout small).destination = doubleRegion parent.cpu := by
    rw [dst]; rfl
  have writeStack (p : Word) (hit : (BlsG2Double.ARM64.stackRegion small).Contains p) :
      (stackRegion parent.cpu).Contains p := by
    rw [st] at hit
    exact slice_inside _ _ _ parent.stackValid (by change _ ≤ 2592; decide) (by decide) p hit
  have codeValid (image : D) : (BlsG2Double.ARM64.imageRegion (doubleBase base) image).Valid :=
    parent.codeValid (.child image)
  refine {
    cpu := small, pc := r.pc, live := r.live, codeValid := codeValid,
    poolValid := parent.poolValid, squaredValid := parent.squaredValid,
    stackValid := by rw [st]; exact slice_valid _ _ _ parent.stackValid (by change _ ≤ 2592; decide) (by decide),
    sourceValid := src ▸ parent.sourceValid false,
    outputValid := by
      rw [output,double_region_slice]
      exact slice_valid _ _ _ parent.stackValid (by change _ ≤ 2592; decide) (by decide),
    permissions := view_scoped _ _,
    code := ?_, aliases := ?_, stackSource := ?_, stackOutput := ?_, stackPool := ?_,
    stackSquared := ?_, stackCode := ?_, outPool := ?_, outSquared := ?_, outCode := ?_,
    readSource := ?_, readPool := ?_, readSquared := ?_, readStack := ?_, writeStack := ?_,
    writeOutput := ?_, aligned := ?_, alignedReturn := ?_, alignedSource := src ▸ parent.alignedSource false,
    alignedOutput := ?_, canonical := ?_, modulusMatches := ?_, inverseMatches := ?_, squaredMatches := ?_ }
  · intro image
    apply code_view (r.loaded (.child image))
    intro j fits
    change sc.protected ((image.program (doubleBase base)).base + BitVec.ofNat 64 j)
    rw [image_base]
    exact .inl (.inl ⟨image,caller_region_contains_offset _ (codeValid image) j
      (lt_of_lt_of_le fits (image_extent base image))⟩)
  · apply Or.inr
    rw [output,src]
    exact fun p hit => parent.stackSource false p ⟨inside_double parent p hit.1,hit.2⟩
  · rw [src]
    exact fun p hit => parent.stackSource false p ⟨writeStack p hit.1,hit.2⟩
  · rw [st,output,double_region_slice]
    exact slices_disjoint _ 0 1440 1440 288 parent.stackValid (by decide) (by change _ ≤ 2592; decide) (by decide) (by decide)
  · exact fun p hit => parent.stackPool p ⟨writeStack p hit.1,hit.2⟩
  · exact fun p hit => parent.stackSquared p ⟨writeStack p hit.1,hit.2⟩
  · exact fun image p hit => parent.stackCode (.child image) p ⟨writeStack p hit.1,hit.2⟩
  · rw [output]
    exact fun p hit => parent.stackPool p ⟨inside_double parent p hit.1,hit.2⟩
  · rw [output]
    exact fun p hit => parent.stackSquared p ⟨inside_double parent p hit.1,hit.2⟩
  · intro image
    rw [output]
    exact fun p hit => parent.stackCode (.child image) p ⟨inside_double parent p hit.1,hit.2⟩
  · intro p hit
    apply restrict_byte_read (sc := sc)
    · by_cases aliases : (pointRegion (BlsG2Double.ARM64.layout s).destination).Contains p
      · exact .inr (.inl aliases)
      · exact .inl (.inr (.inr (.inr ⟨hit,aliases⟩)))
    · apply r.context.readable
      rw [src] at hit
      exact parent.readSource false p hit
  · intro p hit
    apply restrict_byte_read (sc := sc) (.inl (.inr (.inl hit)))
    exact r.context.readable _ _ (parent.readPool p hit)
  · intro p hit
    apply restrict_byte_read (sc := sc) (.inl (.inr (.inr (.inl hit))))
    exact r.context.readable _ _ (parent.readSquared p hit)
  · intro p hit
    apply restrict_byte_read (sc := sc) (.inr (.inr hit))
    exact r.context.readable _ _ (parent.readStack p (writeStack p hit))
  · intro p hit
    apply restrict_byte_write (sc := sc) (.inr hit)
    exact r.context.writable _ _ (parent.writeStack p (writeStack p hit))
  · intro p hit
    apply restrict_byte_write (sc := sc) (.inl hit)
    exact r.context.writable _ _ (parent.writeStack p (inside_double parent p (output ▸ hit)))
  · change ((s.sp &&& 15#64) == 0#64) = true
    rw [r.pointers.work]
    exact beq_iff_eq.mpr (aligned_sub _ 1152#64 (beq_iff_eq.mp parent.aligned) (by decide))
  · rw [view_reg,r.lr]
    have align := (codeLoaded_iff.mp (parent.code .wrapper)).1
    change base.toNat % 4 = 0 at align
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,align]
    decide
  · rw [dst]
    have aligned := area_aligned parent (.temporary 0)
    change ((layout parent.cpu).work+0#64).toNat % 8 = 0 at aligned
    simpa only [BitVec.add_zero] using aligned
  · intro i
    change reduced (readFp2 (restrictMem sc s.mem) ((BlsG2Double.ARM64.layout small).source +
      BitVec.ofNat 64 (96*Fin.val i))).values
    rw [readFp2_restricted,src]
    exact r.canonical i
  · rw [view_mem,readWords_restricted]
    exact r.context.modulus
  · rw [view_mem,restricted_read64]
    exact r.context.inverse
  · rw [view_mem]
    simpa only [BlsFp2Mul.ARM64.readWords,restricted_read64] using r.context.squared

theorem double_path {base : Word} (parent : Invocation base) {s : Arm64.State}
    (r : AtDouble base parent.cpu s) :
    let c := doubleInvocation parent r
    ∃ out events restricted, LinkedExecution base s events out ∧
      BlsG2Double.ARM64.Transcript (doubleBase base) c.cpu restricted events ∧
      BlsG2Double.ARM64.SerialResult c restricted ∧ restricted = view (nestedScope base s) out ∧
      ∀ p, ¬(nestedScope base s).exclusive p → out.mem.cells p = s.mem.cells p := by
  let c := doubleInvocation parent r
  obtain ⟨_,events,path,route,result⟩ := BlsG2Double.ARM64.serial c (double_aligned parent)
  obtain ⟨actual,walk,viewOut,frame⟩ :=
    Crypto.BlsFp12Mul.ARM64.restore_linked_path (scope := nestedScope base s) (lift_child path) s (by rfl)
  exact ⟨actual,events,_,walk,route,result,viewOut,frame⟩

end Crypto.BlsG2Add.ARM64
