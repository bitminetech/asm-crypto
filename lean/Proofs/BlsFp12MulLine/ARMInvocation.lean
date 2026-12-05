import Proofs.BlsFp12MulLine.ARMLinked
import Proofs.BlsFp12MulLine.Memory
import Proofs.BlsFp6Mul.ARMInvocation
import Proofs.BlsFp6MulV.ARMEqual

namespace Crypto.BlsFp12MulLine.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFp6Neg (readFp2)

def stack (s : Arm64.State) : Region := ⟨s.sp - 1824#64, 1824⟩
def parent (s : Arm64.State) : Region := slice (stack s) 1728 96

def layout (s : Arm64.State) : Layout :=
  ⟨s.readReg64 .x0, s.readReg64 .x1, s.sp - 1440#64, slice (stack s) 0 384⟩

def imageRegion (base : Word) (image : Image) : Region :=
  match image with
  | .wrapper => ⟨base, 600⟩
  | .multiply2 => BlsFp2Mul.ARM64.codeRegion (base + BitVec.ofInt 64 arm64Mul2Delta)
  | .add2 => BlsFp2Add.ARM64.imageRegion (base + BitVec.ofInt 64 arm64Add2Delta)
  | .subtract2 => BlsFp2Sub.ARM64.imageRegion (base + BitVec.ofInt 64 arm64Sub2Delta)
  | .twist2 i => BlsFp2MulNr.ARM64.imageRegion (base + BitVec.ofInt 64 arm64Twist2Delta) i
  | .add6 => BlsFp6Add.ARM64.imageRegion (base + BitVec.ofInt 64 arm64Add6Delta)
  | .subtract6 => BlsFp6Sub.ARM64.imageRegion (base + BitVec.ofInt 64 arm64Sub6Delta)
  | .rotate6 i => BlsFp6MulV.ARM64.imageRegion (base + BitVec.ofInt 64 arm64Rotate6Delta) i

def constants (base : Word) : Region :=
  BlsFp2Mul.ARM64.constants (base + BitVec.ofInt 64 arm64Mul2Delta)

def squared (base : Word) : Region :=
  BlsFp2Mul.ARM64.squared (base + BitVec.ofInt 64 arm64Mul2Delta)

def parameters (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (∃ image : Image, (imageRegion base image).Contains p) ∨ (constants base).Contains p ∨
    (squared base).Contains p ∨
    (layout s).lineRegion.Contains p
  exclusive p := (layout s).stateRegion.Contains p ∨ (stack s).Contains p

structure Invocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  placed : ∀ image, (Image.program image base).CodeLoaded cpu.mem
  permissionScope : ScopedPermissions (parameters base cpu) cpu.mem
  codeValid : ∀ image, (imageRegion base image).Valid
  stackValid : (stack cpu).Valid
  lineValid : (layout cpu).lineRegion.Valid
  stateValid : (layout cpu).stateRegion.Valid
  constantsValid : (constants base).Valid
  squaredValid : (squared base).Valid
  stackCode : ∀ image, (stack cpu).Disjoint (imageRegion base image)
  stackLine : (stack cpu).Disjoint (layout cpu).lineRegion
  stackState : (stack cpu).Disjoint (layout cpu).stateRegion
  stackConstants : (stack cpu).Disjoint (constants base)
  stackSquared : (stack cpu).Disjoint (squared base)
  stateCode : ∀ image, (layout cpu).stateRegion.Disjoint (imageRegion base image)
  stateConstants : (layout cpu).stateRegion.Disjoint (constants base)
  stateSquared : (layout cpu).stateRegion.Disjoint (squared base)
  stateLine : (layout cpu).stateRegion.Disjoint (layout cpu).lineRegion
  stateCanonical : ∀ i : Fin 6,
    (readFp2 cpu.mem ((Operand.writable (.accumulator i)).address (layout cpu))).canonical
  lineCanonical : ∀ i : Fin 3, (readFp2 cpu.mem ((Operand.line i).address (layout cpu))).canonical
  modulusValue : pack (Crypto.BlsFp2Mul.ARM64.readWords cpu.mem (constants base).base 6) = BlsFpNeg.modulus
  inverseValue : cpu.mem.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  squareValue : pack (Crypto.BlsFp2Mul.ARM64.readWords cpu.mem (squared base).base 12) =
    BlsFpNeg.modulus * BlsFpNeg.modulus
  readConstants : ∀ p, (constants base).Contains p → cpu.mem.canRead p 1 = true
  readSquared : ∀ p, (squared base).Contains p → cpu.mem.canRead p 1 = true
  readState : ∀ p, (layout cpu).stateRegion.Contains p → cpu.mem.canRead p 1 = true
  readLine : ∀ p, (layout cpu).lineRegion.Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stack cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stack cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeState : ∀ p, (layout cpu).stateRegion.Contains p → cpu.mem.canWrite p 1 = true
  constantsAligned : (constants base).base.toNat % 8 = 0
  stackAligned : cpu.spAligned = true
  saveAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  workAligned : (layout cpu).scratch.toNat % 16 = 0
  lineAligned : (layout cpu).line.toNat % 8 = 0
  stateAligned : (layout cpu).accumulator.toNat % 8 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0

theorem work_slice (s : Arm64.State) : (layout s).workRegion = slice (stack s) 384 1344 := by
  have eq : s.sp - 1824#64 + 384#64 = s.sp - 1440#64 := by bv_omega
  simp only [Layout.workRegion, layout, stack, slice, eq]

theorem parent_base (s : Arm64.State) : (parent s).base = s.sp - 96#64 := by
  change s.sp - 1824#64 + 1728#64 = _
  bv_omega

theorem work_inside {base : Word} (c : Invocation base) (p : Word) :
    ((layout c.cpu).workRegion).Contains p → (stack c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ 384 1344 c.stackValid (by change _ ≤ 1824; decide) (by decide) p

theorem layout_valid {base : Word} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.stateValid, c.lineValid, ?_, c.stateLine, ?_, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change _ ≤ 1824; decide) (by decide)
  · exact fun p both => c.stackState p ⟨work_inside c p both.2, both.1⟩
  · exact fun p both => c.stackLine p ⟨work_inside c p both.2, both.1⟩
  · intro p both
    exact c.stackState p ⟨slice_inside _ 0 384 c.stackValid (by change 384 ≤ 1824; decide) (by decide) p both.1, both.2⟩
  · intro p both
    exact c.stackLine p ⟨slice_inside _ 0 384 c.stackValid (by change 384 ≤ 1824; decide) (by decide) p both.1, both.2⟩
  · rw [work_slice]
    exact slices_disjoint (stack c.cpu) 0 384 384 1344 c.stackValid
      (by decide) (by change _ ≤ 1824; decide) (by decide) (by decide)

end Crypto.BlsFp12MulLine.ARM64
