import Proofs.BlsFp12CyclotomicSquare.ARMLinked
import Proofs.BlsFp12CyclotomicSquare.Memory
import Proofs.BlsFp6Mul.ARMInvocation

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFp6Neg (readFp2)

def stack (s : Arm64.State) : Region := ⟨s.sp - 1248#64, 1248⟩
def parent (s : Arm64.State) : Region := slice (stack s) 1152 96

def layout (s : Arm64.State) : Layout :=
  ⟨s.readReg64 .x0, s.readReg64 .x1, s.sp - 864#64, slice (stack s) 0 384⟩

def imageRegion (base : Word) : Image → Region
  | .wrapper => ⟨base, 780⟩
  | .multiply => BlsFp2Mul.ARM64.codeRegion (base + BitVec.ofInt 64 arm64MulDelta)
  | .addition => BlsFp2Add.ARM64.imageRegion (base + BitVec.ofInt 64 arm64AddDelta)
  | .subtract => BlsFp2Sub.ARM64.imageRegion (base + BitVec.ofInt 64 arm64SubDelta)
  | .nonresidue i => BlsFp2MulNr.ARM64.imageRegion (base + BitVec.ofInt 64 arm64NrDelta) i

def constants (base : Word) : Region :=
  BlsFp2Mul.ARM64.constants (base + BitVec.ofInt 64 arm64MulDelta)

def squared (base : Word) : Region :=
  BlsFp2Mul.ARM64.squared (base + BitVec.ofInt 64 arm64MulDelta)

def parameters (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (∃ image : Image, (imageRegion base image).Contains p) ∨ (constants base).Contains p ∨
    (squared base).Contains p ∨
    ((layout s).inPlace = false ∧ (layout s).inputRegion.Contains p)
  exclusive p := (layout s).resultRegion.Contains p ∨ (stack s).Contains p

structure Invocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  placed : ∀ image, (Image.program base image).CodeLoaded cpu.mem
  permissionScope : ScopedPermissions (parameters base cpu) cpu.mem
  codeValid : ∀ image, (imageRegion base image).Valid
  stackValid : (stack cpu).Valid
  inputValid : (layout cpu).inputRegion.Valid
  resultValid : (layout cpu).resultRegion.Valid
  compatible : (layout cpu).result = (layout cpu).input ∨
    (layout cpu).resultRegion.Disjoint (layout cpu).inputRegion
  constantsValid : (constants base).Valid
  squaredValid : (squared base).Valid
  stackCode : ∀ image, (stack cpu).Disjoint (imageRegion base image)
  stackInput : (stack cpu).Disjoint (layout cpu).inputRegion
  stackResult : (stack cpu).Disjoint (layout cpu).resultRegion
  stackConstants : (stack cpu).Disjoint (constants base)
  stackSquared : (stack cpu).Disjoint (squared base)
  resultCode : ∀ image, (layout cpu).resultRegion.Disjoint (imageRegion base image)
  resultConstants : (layout cpu).resultRegion.Disjoint (constants base)
  resultSquared : (layout cpu).resultRegion.Disjoint (squared base)
  inputCanonical : ∀ i : Fin 6, (readFp2 cpu.mem ((Operand.input i).address (layout cpu))).canonical
  modulusValue : pack (BlsFp2Mul.ARM64.readWords cpu.mem (constants base).base 6) = BlsFpNeg.modulus
  inverseValue : cpu.mem.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  squareValue : pack (BlsFp2Mul.ARM64.readWords cpu.mem (squared base).base 12) =
    BlsFpNeg.modulus * BlsFpNeg.modulus
  readConstants : ∀ p, (constants base).Contains p → cpu.mem.canRead p 1 = true
  readSquared : ∀ p, (squared base).Contains p → cpu.mem.canRead p 1 = true
  readInput : ∀ p, (layout cpu).inputRegion.Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stack cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stack cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeResult : ∀ p, (layout cpu).resultRegion.Contains p → cpu.mem.canWrite p 1 = true
  constantsAligned : (constants base).base.toNat % 8 = 0
  stackAligned : cpu.spAligned = true
  saveAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  workAligned : (layout cpu).work.toNat % 16 = 0
  inputAligned : (layout cpu).input.toNat % 8 = 0
  resultAligned : (layout cpu).result.toNat % 8 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0

theorem work_slice (s : Arm64.State) : (layout s).workRegion = slice (stack s) 384 768 := by
  have eq : s.sp - 1248#64 + 384#64 = s.sp - 864#64 := by bv_omega
  simp only [Layout.workRegion, layout, stack, slice, eq]

theorem parent_base (s : Arm64.State) : (parent s).base = s.sp - 96#64 := by
  change s.sp - 1248#64 + 1152#64 = _
  bv_omega

theorem work_inside {base : Word} (c : Invocation base) (p : Word) :
    ((layout c.cpu).workRegion).Contains p → (stack c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ 384 768 c.stackValid (by change _ ≤ 1248; decide) (by decide) p

theorem child_inside {base : Word} (c : Invocation base) (p : Word) :
    (layout c.cpu).child.Contains p → (stack c.cpu).Contains p :=
  slice_inside _ 0 384 c.stackValid (by change 384 ≤ 1248; decide) (by decide) p

theorem layout_valid {base : Word} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.resultValid, c.inputValid, ?_, c.compatible, ?_, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change _ ≤ 1248; decide) (by decide)
  · exact fun p ⟨work, result⟩ => c.stackResult p ⟨work_inside c p work, result⟩
  · exact fun p ⟨work, input⟩ => c.stackInput p ⟨work_inside c p work, input⟩
  · exact fun p ⟨child, result⟩ => c.stackResult p ⟨child_inside c p child, result⟩
  · exact fun p ⟨child, input⟩ => c.stackInput p ⟨child_inside c p child, input⟩
  · rw [work_slice]
    exact slices_disjoint (stack c.cpu) 0 384 384 768 c.stackValid
      (by decide) (by change _ ≤ 1248; decide) (by decide) (by decide)

end Crypto.BlsFp12CyclotomicSquare.ARM64
