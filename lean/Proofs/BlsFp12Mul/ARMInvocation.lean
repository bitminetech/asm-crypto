import Proofs.BlsFp12Mul.ARMLinked
import Proofs.BlsFp12Mul.Memory
import Proofs.BlsFp6Mul.ARMInvocation
import Proofs.BlsFp6MulV.ARMEqual

namespace Crypto.BlsFp12Mul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrMul (pack)

def stack (s : Arm64.State) : Region := ⟨s.sp - 2496#64, 2496⟩
def parent (s : Arm64.State) : Region := slice (stack s) 2400 96

def layout (s : Arm64.State) : Layout :=
  ⟨s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2, s.sp - 1248#64, slice (stack s) 0 1248⟩

def imageRegion (base : Word) (image : Image) : Region :=
  match image with
  | .wrapper => ⟨base, 368⟩
  | .multiply i => BlsFp6Mul.ARM64.imageRegion (base + BitVec.ofInt 64 arm64MulDelta) i
  | .addition => BlsFp6Add.ARM64.imageRegion (base + BitVec.ofInt 64 arm64AddDelta)
  | .subtract => BlsFp6Sub.ARM64.imageRegion (base + BitVec.ofInt 64 arm64SubDelta)
  | .rotation i => BlsFp6MulV.ARM64.imageRegion (base + BitVec.ofInt 64 arm64RotateDelta) i

def constants (base : Word) : Region :=
  BlsFp6Mul.ARM64.constants (base + BitVec.ofInt 64 arm64MulDelta)

def squared (base : Word) : Region :=
  BlsFp6Mul.ARM64.squared (base + BitVec.ofInt 64 arm64MulDelta)

def parameters (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (∃ image : Image, (imageRegion base image).Contains p) ∨ (constants base).Contains p ∨
    (squared base).Contains p ∨
    (((whole (layout s).left).Contains p ∨ (whole (layout s).right).Contains p) ∧
      ¬ (whole (layout s).result).Contains p)
  exclusive p := (whole (layout s).result).Contains p ∨ (stack s).Contains p

structure Invocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  placed : ∀ image, (Image.program image base).CodeLoaded cpu.mem
  permissionScope : ScopedPermissions (parameters base cpu) cpu.mem
  codeValid : ∀ image, (imageRegion base image).Valid
  stackValid : (stack cpu).Valid
  leftValid : (whole (layout cpu).left).Valid
  rightValid : (whole (layout cpu).right).Valid
  resultValid : (whole (layout cpu).result).Valid
  constantsValid : (constants base).Valid
  squaredValid : (squared base).Valid
  stackCode : ∀ image, (stack cpu).Disjoint (imageRegion base image)
  stackLeft : (stack cpu).Disjoint (whole (layout cpu).left)
  stackRight : (stack cpu).Disjoint (whole (layout cpu).right)
  stackResult : (stack cpu).Disjoint (whole (layout cpu).result)
  stackConstants : (stack cpu).Disjoint (constants base)
  stackSquared : (stack cpu).Disjoint (squared base)
  resultCode : ∀ image, (whole (layout cpu).result).Disjoint (imageRegion base image)
  resultConstants : (whole (layout cpu).result).Disjoint (constants base)
  resultSquared : (whole (layout cpu).result).Disjoint (squared base)
  aliasLeft : (layout cpu).result = (layout cpu).left ∨
    (whole (layout cpu).result).Disjoint (whole (layout cpu).left)
  aliasRight : (layout cpu).result = (layout cpu).right ∨
    (whole (layout cpu).result).Disjoint (whole (layout cpu).right)
  leftCanonical : isCanonical cpu.mem (layout cpu).left
  rightCanonical : isCanonical cpu.mem (layout cpu).right
  modulusValue : pack (Crypto.BlsFp2Mul.ARM64.readWords cpu.mem (constants base).base 6) = BlsFpNeg.modulus
  inverseValue : cpu.mem.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  squareValue : pack (Crypto.BlsFp2Mul.ARM64.readWords cpu.mem (squared base).base 12) =
    BlsFpNeg.modulus * BlsFpNeg.modulus
  readConstants : ∀ p, (constants base).Contains p → cpu.mem.canRead p 1 = true
  readSquared : ∀ p, (squared base).Contains p → cpu.mem.canRead p 1 = true
  readLeft : ∀ p, (whole (layout cpu).left).Contains p → cpu.mem.canRead p 1 = true
  readRight : ∀ p, (whole (layout cpu).right).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stack cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stack cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeResult : ∀ p, (whole (layout cpu).result).Contains p → cpu.mem.canWrite p 1 = true
  constantsAligned : (constants base).base.toNat % 8 = 0
  stackAligned : cpu.spAligned = true
  saveAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  workAligned : (layout cpu).work.toNat % 16 = 0
  leftAligned : (layout cpu).left.toNat % 8 = 0
  rightAligned : (layout cpu).right.toNat % 8 = 0
  resultAligned : (layout cpu).result.toNat % 8 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0

theorem work_slice (s : Arm64.State) : workArea (layout s) = slice (stack s) 1248 1152 := by
  have eq : s.sp - 2496#64 + 1248#64 = s.sp - 1248#64 := by bv_omega
  simp only [workArea, layout, stack, slice, eq]

theorem parent_base (s : Arm64.State) : (parent s).base = s.sp - 96#64 := by
  change s.sp - 2496#64 + 2400#64 = _
  bv_omega

theorem work_inside {base : Word} (c : Invocation base) (p : Word) :
    (workArea (layout c.cpu)).Contains p → (stack c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ 1248 1152 c.stackValid (by change _ ≤ 2496; decide) (by decide) p

theorem layout_valid {base : Word} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.resultValid, c.leftValid, c.rightValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change _ ≤ 2496; decide) (by decide)
  · exact fun p both => c.stackLeft p ⟨work_inside c p both.1, both.2⟩
  · exact fun p both => c.stackRight p ⟨work_inside c p both.1, both.2⟩
  · exact fun p both => c.stackResult p ⟨work_inside c p both.1, both.2⟩
  · rw [work_slice]
    exact slices_disjoint (stack c.cpu) 0 1248 1248 1152 c.stackValid
      (by decide) (by change _ ≤ 2496; decide) (by decide) (by decide)
  · intro p both
    exact c.stackLeft p ⟨slice_inside _ 0 1248 c.stackValid (by change _ ≤ 2496; decide) (by decide) p both.1, both.2⟩
  · intro p both
    exact c.stackRight p ⟨slice_inside _ 0 1248 c.stackValid (by change _ ≤ 2496; decide) (by decide) p both.1, both.2⟩
  · intro p both
    exact c.stackResult p ⟨slice_inside _ 0 1248 c.stackValid (by change _ ≤ 2496; decide) (by decide) p both.1, both.2⟩

end Crypto.BlsFp12Mul.ARM64
