import Proofs.BlsG1Add.ARMStandardEntry
import Proofs.BlsG1Add.ARMStandardLinked
import Proofs.BlsFpAdd.ARMStandardEqual
import Proofs.BlsFpSub.ARMStandardEqual

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Double (pointRegion Operation)
open Crypto.BlsG1Add
open Crypto.BlsG1Add.ARM64 (layout)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def constantPool (base : Word) : Operation → Region
  | .add => ⟨base + 58624#64, 48⟩
  | .sub => ⟨base + 58824#64, 48⟩
  | .mul => ⟨base + 60704#64, 56⟩
def onePool (base : Word) : Region := ⟨base + 54336#64, 48⟩
def stackRegion (s : Arm64.State) : Region := ⟨s.sp - 1424#64, 1424⟩
def imageRegion (base : Word) : Image → Region
  | .wrapper => ⟨base, 652⟩
  | .selector => ⟨base + BitVec.ofInt 64 Crypto.BlsG1Add.StandardImage.arm64SelectDelta, 472⟩
  | .double => ⟨base + BitVec.ofInt 64 Crypto.BlsG1Add.StandardImage.arm64DoubleDelta, 648⟩
  | .add => Crypto.BlsFpAdd.ARM64.Standard.imageRegion (base + BitVec.ofInt 64 Crypto.BlsG1Add.StandardImage.arm64AddDelta)
  | .sub => Crypto.BlsFpSub.ARM64.Standard.imageRegion (base + BitVec.ofInt 64 Crypto.BlsG1Add.StandardImage.arm64SubDelta)
  | .mul => Crypto.BlsFpMul.ARM64.StandardCall.imageRegion (base + BitVec.ofInt 64 Crypto.BlsG1Add.StandardImage.arm64MulDelta)

def scopeAt (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (∃ image, (imageRegion base image).Contains p) ∨ (∃ op, (constantPool base op).Contains p) ∨ (onePool base).Contains p ∨
      ((∃ second, (pointRegion (source (layout s) second)).Contains p) ∧ ¬(pointRegion (layout s).destination).Contains p)
  exclusive p := (pointRegion (layout s).destination).Contains p ∨ (stackRegion s).Contains p

def ImagesLoaded (base : Word) (s : Arm64.State) : Prop :=
  ∀ image : Image, (image.program base).CodeLoaded s.mem

structure Invocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  code : ImagesLoaded base cpu
  codeValid : ∀ image, (imageRegion base image).Valid
  poolValid : ∀ op, (constantPool base op).Valid
  oneValid : (onePool base).Valid
  stackValid : (stackRegion cpu).Valid
  sourceValid : ∀ second, (pointRegion (source (layout cpu) second)).Valid
  outputValid : (pointRegion (layout cpu).destination).Valid
  aliases : ∀ second, (layout cpu).destination = source (layout cpu) second ∨
    (pointRegion (layout cpu).destination).Disjoint (pointRegion (source (layout cpu) second))
  stackSource : ∀ second, (stackRegion cpu).Disjoint (pointRegion (source (layout cpu) second))
  stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination)
  stackPool : ∀ op, (stackRegion cpu).Disjoint (constantPool base op)
  stackOne : (stackRegion cpu).Disjoint (onePool base)
  stackCode : ∀ image, (stackRegion cpu).Disjoint (imageRegion base image)
  outPool : ∀ op, (pointRegion (layout cpu).destination).Disjoint (constantPool base op)
  outOne : (pointRegion (layout cpu).destination).Disjoint (onePool base)
  outCode : ∀ image, (pointRegion (layout cpu).destination).Disjoint (imageRegion base image)
  readSource : ∀ second p, (pointRegion (source (layout cpu) second)).Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ op p, (constantPool base op).Contains p → cpu.mem.canRead p 1 = true
  readOne : ∀ p, (onePool base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (pointRegion (layout cpu).destination).Contains p → cpu.mem.canWrite p 1 = true
  aligned : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedSource : ∀ second, (source (layout cpu) second).toNat % 8 = 0
  alignedOutput : (layout cpu).destination.toNat % 8 = 0
  canonical : ∀ second i, inputValue (layout cpu) cpu.mem second i < modulus
  modulusMatches : ∀ op, readWords cpu.mem (constantPool base op).base = modulusWords
  oneMatches : (readWords cpu.mem (onePool base).base).value = 2^384 % modulus
  inverseMatches : cpu.mem.read64 ((constantPool base .mul).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

theorem spill_slice (s : Arm64.State) : (layout s).spill = slice (stackRegion s) 576 32 := by
  have offset : s.sp - 848#64 = s.sp - 1424#64 + 576#64 := by bv_omega
  simpa [layout, stackRegion, slice] using congrArg (fun p => (⟨p, 32⟩ : Region)) offset

theorem work_slice (s : Arm64.State) : workRegion (layout s) = slice (stackRegion s) 608 720 := by
  unfold layout workRegion stackRegion slice
  congr 1
  bv_omega

theorem spill_valid {base : Word} (c : Invocation base) : (layout c.cpu).spill.Valid := by
  rw [spill_slice]
  exact slice_valid _ _ _ c.stackValid (by change _ ≤ 1424; decide) (by decide)

theorem spill_inside {base : Word} (c : Invocation base) (p : Word) :
    (layout c.cpu).spill.Contains p → (stackRegion c.cpu).Contains p := by
  rw [spill_slice]
  exact slice_inside _ _ _ c.stackValid (by change _ ≤ 1424; decide) (by decide) p

theorem work_inside {base : Word} (c : Invocation base) (p : Word) :
    (workRegion (layout c.cpu)).Contains p → (stackRegion c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ _ _ c.stackValid (by change _ ≤ 1424; decide) (by decide) p

theorem layout_valid {base : Word} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.sourceValid, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change _ ≤ 1424; decide) (by decide)
  · intro second p h
    exact c.stackSource second p ⟨work_inside c p h.2, h.1⟩
  · intro second p h
    exact c.stackSource second p ⟨spill_inside c p h.1, h.2⟩
  · rw [spill_slice, work_slice]
    exact slices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change _ ≤ 1424; decide) (by decide) (by decide)

theorem operand_valid {base : Word} (c : Invocation base) (op : Operand) :
    (op.region (layout c.cpu)).Valid := by
  cases op with
  | first i => exact inputSlot_valid (layout_valid c) false i
  | second i => exact inputSlot_valid (layout_valid c) true i
  | temporary i => exact workSlot_valid (layout_valid c) i

theorem operand_spill {base : Word} (c : Invocation base) (op : Operand) :
    (layout c.cpu).spill.Disjoint (op.region (layout c.cpu)) := by
  intro p h
  cases op with
  | first i => exact c.stackSource false p ⟨spill_inside c p h.1, inputSlot_inside (layout_valid c) false i p h.2⟩
  | second i => exact c.stackSource true p ⟨spill_inside c p h.1, inputSlot_inside (layout_valid c) true i p h.2⟩
  | temporary i => exact (layout_valid c).spillWork p ⟨h.1, workSlot_inside (layout_valid c) i p h.2⟩

structure Context (base : Word) (initial current : Arm64.State) : Prop where
  perms : ∀ p, current.mem.perm p = initial.mem.perm p
  readable : ∀ p size, initial.mem.canRead p size = true → current.mem.canRead p size = true
  modulus : ∀ op, readWords current.mem (constantPool base op).base = modulusWords
  inverse : current.mem.read64 ((constantPool base .mul).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem Context.writable {base : Word} {s t : Arm64.State} (ctx : Context base s t) (p : Word) (size : Nat)
    (granted : s.mem.canWrite p size = true) : t.mem.canWrite p size = true := by
  unfold Arm64.Memory.canWrite at *
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i hi
  rw [ctx.perms]
  exact (allPerm_true_iff _ _ _ _).mp granted i hi

theorem read_operand {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context base c.cpu s) (op : Operand) : Reads s.mem (op.region (layout c.cpu)).base := by
  intro i
  apply ctx.readable
  apply caller_region_read _ _ (operand_valid c op)
  · intro p h
    cases op with
    | first index => exact c.readSource false p (inputSlot_inside (layout_valid c) false index p h)
    | second index => exact c.readSource true p (inputSlot_inside (layout_valid c) true index p h)
    | temporary index => exact c.readStack p (work_inside c p (workSlot_inside (layout_valid c) index p h))
  · have width : (op.region (layout c.cpu)).bytes = 48 := by cases op <;> rfl
    rw [width]
    have := i.isLt
    omega

theorem write_work {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context base c.cpu s) (i : Fin 15) : Writes s.mem (workSlot (layout c.cpu) i).base := by
  intro j
  apply ctx.writable
  apply caller_region_write _ _ (workSlot_valid (layout_valid c) i)
  · exact fun p h => c.writeStack p (work_inside c p (workSlot_inside (layout_valid c) i p h))
  · change _ ≤ 48
    have := j.isLt
    omega

theorem read_modulus {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context base c.cpu s) (op : Operation) : Reads s.mem (constantPool base op).base := by
  intro i
  apply ctx.readable
  apply caller_region_read _ _ (c.poolValid op) (c.readPool op)
  cases op <;> simp only [constantPool] <;> have := i.isLt <;> omega

theorem local_apart (left right : Region) (vl : left.Valid) (vr : right.Valid) (sep : left.Disjoint right) :
    Crypto.BlsFpMul.ARM64.apart left.base left.bytes right.base right.bytes := by
  intro i fits
  exact caller_outside_delta left vl _ (fun hit =>
    sep _ ⟨hit, caller_region_contains_offset right vr i fits⟩)

theorem aligned_sub (sp delta : Word) (aligned : sp &&& 15#64 = 0#64)
    (multiple : delta.toNat % 16 = 0) : (sp - delta) &&& 15#64 = 0#64 := by
  have spAligned : sp.toNat % 16 = 0 := by
    have masked := congrArg BitVec.toNat aligned
    rw [BitVec.toNat_and] at masked
    change sp.toNat &&& (2^4-1) = 0 at masked
    rwa [Nat.and_two_pow_sub_one_eq_mod] at masked
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (sp-delta).toNat &&& (2^4-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub,
    Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  have bound := delta.isLt
  rw [show 2^64-delta.toNat = 16*(2^64/16-delta.toNat/16) by omega, Nat.add_mod, spAligned]
  simp

end Crypto.BlsG1Add.Standard.ARM64
