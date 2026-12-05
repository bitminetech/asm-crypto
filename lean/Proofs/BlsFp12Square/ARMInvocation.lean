import Proofs.BlsFp12Square.ARMLinked
import Proofs.BlsFp12Square.Memory
import Proofs.BlsFp6Mul.ARMInvocation
import Proofs.BlsFp6MulV.ARMEqual

namespace Crypto.BlsFp12Square.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFp12Mul (whole isCanonical)

def stack (s : Arm64.State) : Region := ⟨s.sp - 2208#64, 2208⟩
def parent (s : Arm64.State) : Region := slice (stack s) 2112 96

def layout (s : Arm64.State) : Layout :=
  ⟨s.readReg64 .x0, s.readReg64 .x1, s.sp - 960#64, slice (stack s) 0 1248⟩

def imageRegion (base : Word) (image : Image) : Region :=
  match image with
  | .wrapper => ⟨base, 208⟩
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
    ((whole (layout s).input).Contains p ∧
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
  inputValid : (whole (layout cpu).input).Valid
  resultValid : (whole (layout cpu).result).Valid
  constantsValid : (constants base).Valid
  squaredValid : (squared base).Valid
  stackCode : ∀ image, (stack cpu).Disjoint (imageRegion base image)
  stackInput : (stack cpu).Disjoint (whole (layout cpu).input)
  stackResult : (stack cpu).Disjoint (whole (layout cpu).result)
  stackConstants : (stack cpu).Disjoint (constants base)
  stackSquared : (stack cpu).Disjoint (squared base)
  resultCode : ∀ image, (whole (layout cpu).result).Disjoint (imageRegion base image)
  resultConstants : (whole (layout cpu).result).Disjoint (constants base)
  resultSquared : (whole (layout cpu).result).Disjoint (squared base)
  inputAlias : (layout cpu).result = (layout cpu).input ∨
    (whole (layout cpu).result).Disjoint (whole (layout cpu).input)
  inputCanonical : isCanonical cpu.mem (layout cpu).input
  modulusValue : pack (Crypto.BlsFp2Mul.ARM64.readWords cpu.mem (constants base).base 6) = BlsFpNeg.modulus
  inverseValue : cpu.mem.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  squareValue : pack (Crypto.BlsFp2Mul.ARM64.readWords cpu.mem (squared base).base 12) =
    BlsFpNeg.modulus * BlsFpNeg.modulus
  readConstants : ∀ p, (constants base).Contains p → cpu.mem.canRead p 1 = true
  readSquared : ∀ p, (squared base).Contains p → cpu.mem.canRead p 1 = true
  readInput : ∀ p, (whole (layout cpu).input).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stack cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stack cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeResult : ∀ p, (whole (layout cpu).result).Contains p → cpu.mem.canWrite p 1 = true
  constantsAligned : (constants base).base.toNat % 8 = 0
  stackAligned : cpu.spAligned = true
  saveAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  workAligned : (layout cpu).scratch.toNat % 16 = 0
  inputAligned : (layout cpu).input.toNat % 8 = 0
  resultAligned : (layout cpu).result.toNat % 8 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0

theorem work_slice (s : Arm64.State) : workArea (layout s) = slice (stack s) 1248 864 := by
  have eq : s.sp - 2208#64 + 1248#64 = s.sp - 960#64 := by bv_omega
  simp only [workArea, layout, stack, slice, eq]

theorem parent_base (s : Arm64.State) : (parent s).base = s.sp - 96#64 := by
  change s.sp - 2208#64 + 2112#64 = _
  bv_omega

theorem work_inside {base : Word} (c : Invocation base) (p : Word) :
    (workArea (layout c.cpu)).Contains p → (stack c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ 1248 864 c.stackValid (by change _ ≤ 2208; decide) (by decide) p

theorem layout_valid {base : Word} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.resultValid, c.inputValid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change _ ≤ 2208; decide) (by decide)
  · exact fun p both => c.stackInput p ⟨work_inside c p both.1, both.2⟩
  · exact fun p both => c.stackResult p ⟨work_inside c p both.1, both.2⟩
  · rw [work_slice]
    exact slices_disjoint (stack c.cpu) 0 1248 1248 864 c.stackValid
      (by decide) (by change _ ≤ 2208; decide) (by decide) (by decide)
  · intro p both
    exact c.stackInput p ⟨slice_inside _ 0 1248 c.stackValid (by change _ ≤ 2208; decide) (by decide) p both.1, both.2⟩
  · intro p both
    exact c.stackResult p ⟨slice_inside _ 0 1248 c.stackValid (by change _ ≤ 2208; decide) (by decide) p both.1, both.2⟩

end Crypto.BlsFp12Square.ARM64
