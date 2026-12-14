import Proofs.BlsG2Double.ARMEntry
import Proofs.BlsG2Double.ARMLinked
import Proofs.BlsFp2AddStandard.ARMResources
import Proofs.BlsFp2SubStandard.ARMResources
import Proofs.BlsFp2SquareStandard.ARMInvocation
import Proofs.BlsFp2MulStandard.ARMInvocation

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG2Double.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Mul (reduced)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def constantPool (base : Word) : Region := BlsFp2MulStandard.ARM64.constants (base + BitVec.ofInt 64 arm64MulDelta)

def squaredPool (base : Word) : Region :=
  BlsFp2MulStandard.ARM64.squared (base + BitVec.ofInt 64 arm64MulDelta)
abbrev SquareOperation := BlsFp2SquareStandard.Operation

def squarePool (base : Word) (operation : SquareOperation) : Region :=
  BlsFp2SquareStandard.ARM64.constants (squareBase base) operation

def constantsAt (base p : Word) : Prop :=
  (constantPool base).Contains p ∨ (squaredPool base).Contains p ∨
    ∃ operation, (squarePool base operation).Contains p

def stackRegion (s : Arm64.State) : Region := ⟨s.sp - 896#64, 896⟩
def imageRegion (base : Word) : Image → Region
  | .wrapper => ⟨base, 812⟩
  | .add => Crypto.BlsFp2AddStandard.ARM64.wrapperRegion (addBase base)
  | .sub => Crypto.BlsFp2SubStandard.ARM64.wrapperRegion (subBase base)
  | .mul => Crypto.BlsFp2MulStandard.ARM64.codeRegion (base + BitVec.ofInt 64 arm64MulDelta)
  | .square => BlsFp2SquareStandard.ARM64.imageRegion (squareBase base) .wrapper
  | .squareAdd => BlsFp2SquareStandard.ARM64.imageRegion (squareBase base) .addition
  | .squareSub => BlsFp2SquareStandard.ARM64.imageRegion (squareBase base) .subtract
  | .squareMul => BlsFp2SquareStandard.ARM64.imageRegion (squareBase base) .multiply

def scopeAt (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (∃ image, (imageRegion base image).Contains p) ∨ constantsAt base p ∨
      ((pointRegion (layout s).source).Contains p ∧ ¬(pointRegion (layout s).destination).Contains p)
  exclusive p := (pointRegion (layout s).destination).Contains p ∨ (stackRegion s).Contains p

def ImagesLoaded (base : Word) (s : Arm64.State) : Prop :=
  ∀ image : Image, (image.program base).CodeLoaded s.mem

structure Resources (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  code : ImagesLoaded base cpu
  codeValid : ∀ image, (imageRegion base image).Valid
  poolValid : (constantPool base).Valid
  squarePoolValid : ∀ operation, (squarePool base operation).Valid
  squaredValid : (squaredPool base).Valid
  stackValid : (stackRegion cpu).Valid
  sourceValid : (pointRegion (layout cpu).source).Valid
  outputValid : (pointRegion (layout cpu).destination).Valid
  aliases : (pointRegion (layout cpu).destination).Disjoint (pointRegion (layout cpu).source)
  stackSource : (stackRegion cpu).Disjoint (pointRegion (layout cpu).source)
  stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination)
  stackPool : (stackRegion cpu).Disjoint (constantPool base)
  stackSquarePool : ∀ operation, (stackRegion cpu).Disjoint (squarePool base operation)
  stackSquared : (stackRegion cpu).Disjoint (squaredPool base)
  stackCode : ∀ image, (stackRegion cpu).Disjoint (imageRegion base image)
  outPool : (pointRegion (layout cpu).destination).Disjoint (constantPool base)
  outSquarePool : ∀ operation, (pointRegion (layout cpu).destination).Disjoint (squarePool base operation)
  outSquared : (pointRegion (layout cpu).destination).Disjoint (squaredPool base)
  outCode : ∀ image, (pointRegion (layout cpu).destination).Disjoint (imageRegion base image)
  readSource : ∀ p, (pointRegion (layout cpu).source).Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ p, (constantPool base).Contains p → cpu.mem.canRead p 1 = true
  readSquarePool : ∀ operation p, (squarePool base operation).Contains p → cpu.mem.canRead p 1 = true
  readSquared : ∀ p, (squaredPool base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (pointRegion (layout cpu).destination).Contains p → cpu.mem.canWrite p 1 = true
  alignedBase : base.toNat % 8 = 0
  aligned : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedSource : (layout cpu).source.toNat % 8 = 0
  alignedOutput : (layout cpu).destination.toNat % 8 = 0
  canonical : ∀ i, reduced (inputValue (layout cpu) cpu.mem i)
  modulusMatches : readWords cpu.mem (constantPool base).base = modulusWords
  inverseMatches : cpu.mem.read64 ((constantPool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squaredMatches : pack (BlsFp2Mul.ARM64.readWords cpu.mem (squaredPool base).base 12) = BlsFpNeg.modulus * BlsFpNeg.modulus
  squareModuli : ∀ operation, readWords cpu.mem (squarePool base operation).base = modulusWords
  squareInverse : cpu.mem.read64 ((squarePool base .multiply).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Invocation (base : Word) extends Resources base where
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

theorem spill_slice (s : Arm64.State) : (layout s).spill = slice (stackRegion s) 0 384 := by
  simp [layout, stackRegion, slice]

theorem work_slice (s : Arm64.State) : workRegion (layout s) = slice (stackRegion s) 384 480 := by
  unfold layout workRegion stackRegion slice
  congr 1
  bv_omega

theorem spill_valid {base : Word} (c : Invocation base) : (layout c.cpu).spill.Valid := by
  rw [spill_slice]
  exact slice_valid _ _ _ c.stackValid (by change _ ≤ 896; decide) (by decide)

theorem spill_inside {base : Word} (c : Invocation base) (p : Word) :
    (layout c.cpu).spill.Contains p → (stackRegion c.cpu).Contains p := by
  rw [spill_slice]
  exact slice_inside _ _ _ c.stackValid (by change _ ≤ 896; decide) (by decide) p

theorem work_inside {base : Word} (c : Invocation base) (p : Word) :
    (workRegion (layout c.cpu)).Contains p → (stackRegion c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ _ _ c.stackValid (by change _ ≤ 896; decide) (by decide) p

theorem layout_valid {base : Word} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.sourceValid, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change _ ≤ 896; decide) (by decide)
  · intro p h
    exact c.stackSource p ⟨work_inside c p h.2, h.1⟩
  · intro p h
    exact c.stackSource p ⟨spill_inside c p h.1, h.2⟩
  · rw [spill_slice, work_slice]
    exact slices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change _ ≤ 896; decide) (by decide) (by decide)

theorem operand_valid {base : Word} (c : Invocation base) (op : Operand) :
    (operandRegion (layout c.cpu) op).Valid := by
  cases op with
  | input i => exact inputSlot_valid (layout_valid c) i
  | temporary i => exact workSlot_valid (layout_valid c) i

theorem operand_spill {base : Word} (c : Invocation base) (op : Operand) :
    (layout c.cpu).spill.Disjoint (operandRegion (layout c.cpu) op) := by
  intro p h
  cases op with
  | input i => exact c.stackSource p ⟨spill_inside c p h.1, inputSlot_inside (layout_valid c) i p h.2⟩
  | temporary i => exact (layout_valid c).spillWork p ⟨h.1, workSlot_inside (layout_valid c) i p h.2⟩

structure Context (base : Word) (initial current : Arm64.State) : Prop where
  perms : ∀ p, current.mem.perm p = initial.mem.perm p
  readable : ∀ p size, initial.mem.canRead p size = true → current.mem.canRead p size = true
  modulus : readWords current.mem (constantPool base).base = modulusWords
  inverse : current.mem.read64 ((constantPool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squared : pack (BlsFp2Mul.ARM64.readWords current.mem (squaredPool base).base 12) = BlsFpNeg.modulus * BlsFpNeg.modulus
  squareModulus : ∀ operation, readWords current.mem (squarePool base operation).base = modulusWords
  squareInv : current.mem.read64 ((squarePool base .multiply).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem Context.writable {base : Word} {s t : Arm64.State} (ctx : Context base s t) (p : Word) (size : Nat)
    (granted : s.mem.canWrite p size = true) : t.mem.canWrite p size = true := by
  unfold Arm64.Memory.canWrite at *
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i hi
  rw [ctx.perms]
  exact (allPerm_true_iff _ _ _ _).mp granted i hi

theorem read_operand {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context base c.cpu s) (op : Operand) : ∀ j : Fin 12, s.mem.canRead ((operandRegion (layout c.cpu) op).base + BitVec.ofNat 64 ((8 : Nat) * j.val)) 8 = true := by
  intro i
  apply ctx.readable
  apply caller_region_read _ _ (operand_valid c op)
  · intro p h
    cases op with
    | input index => exact c.readSource p (inputSlot_inside (layout_valid c) index p h)
    | temporary index => exact c.readStack p (work_inside c p (workSlot_inside (layout_valid c) index p h))
  · have width : (operandRegion (layout c.cpu) op).bytes = 96 := by cases op <;> rfl
    rw [width]
    have := i.isLt
    omega

theorem write_work {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context base c.cpu s) (i : Fin 5) : ∀ j : Fin 12, s.mem.canWrite ((workSlot (layout c.cpu) i).base + BitVec.ofNat 64 ((8 : Nat) * j.val)) 8 = true := by
  intro j
  apply ctx.writable
  apply caller_region_write _ _ (workSlot_valid (layout_valid c) i)
  · exact fun p h => c.writeStack p (work_inside c p (workSlot_inside (layout_valid c) i p h))
  · change _ ≤ 96
    have := j.isLt
    omega

theorem read_modulus {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context base c.cpu s) : Reads s.mem (constantPool base).base := by
  intro i
  apply ctx.readable
  exact caller_region_read _ _ c.poolValid c.readPool _ _ (by change _ ≤ 56; have := i.isLt; omega)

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

end Crypto.BlsG2Double.ARM64
