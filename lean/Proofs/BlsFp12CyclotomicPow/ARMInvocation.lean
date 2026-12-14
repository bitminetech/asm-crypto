import Proofs.BlsFp12CyclotomicPow.Exponent
import Proofs.BlsFp12CyclotomicPow.ARMLinked

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word slice slice_inside slice_valid)
open Crypto.BlsFp12Mul (whole element isCanonical toFp12)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrMul (pack)

def resultRegion (s : Arm64.State) : Region := whole (s.readReg64 .x2)
def baseRegion (s : Arm64.State) : Region := whole (s.readReg64 .x0)
def exponentRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 8⟩
def stack (s : Arm64.State) : Region := ⟨s.sp - 3664#64, 3664⟩
def scratch (s : Arm64.State) : Region := slice (stack s) 2992 576
def saveArea (s : Arm64.State) : Region := slice (stack s) 3568 96

def imageRegion (base : Word) : Image → Region
  | .wrapper => ⟨base, 380⟩
  | .square i => BlsFp12CyclotomicSquareStandard.ARM64.codeArea (squareBase base) i
  | .multiply i => BlsFp12MulStandard.ARM64.codeArea (multiplyBase base) i

inductive Constant where
  | one | squareModulus | squareSquared | multiplyModulus | multiplySquared
  | scalar (op : BlsFp12CyclotomicSquareStandard.ARM64.ScalarOp)
  | product (op : BlsFp12MulStandard.ARM64.ModulusUse)

def constantRegion (base : Word) : Constant → Region
  | .one => ⟨base + BitVec.ofInt 64 arm64OneDelta, 48⟩
  | .squareModulus => BlsFp12CyclotomicSquareStandard.ARM64.constantPool (squareBase base)
  | .squareSquared => BlsFp12CyclotomicSquareStandard.ARM64.mulConstants (squareBase base)
  | .multiplyModulus => BlsFp12MulStandard.ARM64.constants (multiplyBase base)
  | .multiplySquared => BlsFp12MulStandard.ARM64.squared (multiplyBase base)
  | .scalar op => BlsFp12CyclotomicSquareStandard.ARM64.scalarPool (squareBase base) op
  | .product op => BlsFp12MulStandard.ARM64.pool (multiplyBase base) op

def parameters (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (∃ i, (imageRegion base i).Contains p) ∨ (∃ i, (constantRegion base i).Contains p) ∨
    (baseRegion s).Contains p ∨ (exponentRegion s).Contains p
  exclusive p := (resultRegion s).Contains p ∨ (stack s).Contains p

def readWords (m : Arm64.Memory) (r : Region) (n : Nat) :=
  BlsFp2Mul.ARM64.readWords m r.base n

structure Invocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  alignedImage : base.toNat % 8 = 0
  live : cpu.status = .Running
  placed : ∀ i, (Image.program base i).CodeLoaded cpu.mem
  permissionScope : ScopedPermissions (parameters base cpu) cpu.mem
  codeValid : ∀ i, (imageRegion base i).Valid
  constantsValid : ∀ i, (constantRegion base i).Valid
  stackValid : (stack cpu).Valid
  stackAvailable : 3664 ≤ cpu.sp.toNat
  baseValid : (baseRegion cpu).Valid
  resultValid : (resultRegion cpu).Valid
  exponentValid : (exponentRegion cpu).Valid
  stackCode : ∀ i, (stack cpu).Disjoint (imageRegion base i)
  stackConstants : ∀ i, (stack cpu).Disjoint (constantRegion base i)
  stackBase : (stack cpu).Disjoint (baseRegion cpu)
  stackResult : (stack cpu).Disjoint (resultRegion cpu)
  stackExponent : (stack cpu).Disjoint (exponentRegion cpu)
  resultCode : ∀ i, (resultRegion cpu).Disjoint (imageRegion base i)
  resultConstants : ∀ i, (resultRegion cpu).Disjoint (constantRegion base i)
  resultExponent : (resultRegion cpu).Disjoint (exponentRegion cpu)
  exponentAligned : (exponentRegion cpu).base.toNat % 8 = 0
  resultBase : (resultRegion cpu).Disjoint (baseRegion cpu)
  baseCanonical : isCanonical cpu.mem (baseRegion cpu).base
  subgroup : ValidBase (toFp12 (element cpu.mem (baseRegion cpu).base))
  scalarAligned : ∀ i, (constantRegion base (.scalar i)).base.toNat % 8 = 0
  productAligned : ∀ i, (constantRegion base (.product i)).base.toNat % 8 = 0
  scalarMatch : ∀ i, BlsFpNeg.ARM64.readWords cpu.mem (constantRegion base (.scalar i)).base = BlsFpNeg.modulusWords
  productMatch : ∀ i, BlsFpNeg.ARM64.readWords cpu.mem (constantRegion base (.product i)).base = BlsFpNeg.modulusWords
  squareMatch : BlsFpNeg.ARM64.readWords cpu.mem (constantRegion base .squareModulus).base = BlsFpNeg.modulusWords
  oneValue : pack (readWords cpu.mem (constantRegion base .one) 6) = 2^384 % BlsFpNeg.modulus
  modulusValue : ∀ i : Bool, let r := constantRegion base (if i then .squareModulus else .multiplyModulus)
    pack (readWords cpu.mem r 6) = BlsFpNeg.modulus ∧
    cpu.mem.read64 (r.base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse ∧
    r.base.toNat % 8 = 0
  squaresValue : ∀ i : Bool, let r := constantRegion base (if i then .squareSquared else .multiplySquared)
    pack (readWords cpu.mem r 12) = BlsFpNeg.modulus * BlsFpNeg.modulus
  readConstants : ∀ i p, (constantRegion base i).Contains p → cpu.mem.canRead p 1 = true
  readBase : ∀ p, (baseRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readExponent : ∀ p, (exponentRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readResult : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeResult : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (stack cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stack cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackAligned : cpu.spAligned = true
  baseAligned : (baseRegion cpu).base.toNat % 8 = 0
  resultAligned : (resultRegion cpu).base.toNat % 8 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0

def exponent (s : Arm64.State) : Word := s.mem.read64 (exponentRegion s).base

structure SamePublic (a b : Arm64.State) : Prop where
  pc : a.pc = b.pc
  result : (resultRegion a).base = (resultRegion b).base
  input : (baseRegion a).base = (baseRegion b).base
  exponentAddress : (exponentRegion a).base = (exponentRegion b).base
  exponentWord : exponent a = exponent b
  stack : a.sp = b.sp
  returnAddress : a.readReg64 .lr = b.readReg64 .lr

theorem save_base (s : Arm64.State) : (saveArea s).base = s.sp - 96#64 := by
  change s.sp - 3664#64 + 3568#64 = _
  bv_omega

theorem scratch_base (s : Arm64.State) : (scratch s).base = s.sp - 672#64 := by
  change s.sp - 3664#64 + 2992#64 = _
  bv_omega

theorem square_stack_inside {base : Word} (c : Invocation base) {s : Arm64.State}
    (sp : s.sp = (scratch c.cpu).base) :
    ∀ p, (BlsFp12CyclotomicSquareStandard.ARM64.frame s).Contains p → (stack c.cpu).Contains p := by
  have eq : BlsFp12CyclotomicSquareStandard.ARM64.frame s = slice (stack c.cpu) 1248 1744 := by
    unfold BlsFp12CyclotomicSquareStandard.ARM64.frame
    rw [sp, scratch_base]
    apply congrArg (fun q => Region.mk q 1744)
    change c.cpu.sp - 672#64 - 1744#64 = c.cpu.sp - 3664#64 + 1248#64
    bv_omega
  rw [eq]
  exact slice_inside _ _ _ c.stackValid (by change _ ≤ 3664; decide) (by decide)

theorem multiply_stack_inside {base : Word} (c : Invocation base) {s : Arm64.State}
    (sp : s.sp = (scratch c.cpu).base) :
    ∀ p, (BlsFp12MulStandard.ARM64.frame s).Contains p → (stack c.cpu).Contains p := by
  have eq : BlsFp12MulStandard.ARM64.frame s = slice (stack c.cpu) 0 2992 := by
    unfold BlsFp12MulStandard.ARM64.frame
    rw [sp, scratch_base]
    apply congrArg (fun q => Region.mk q 2992)
    change c.cpu.sp - 672#64 - 2992#64 = c.cpu.sp - 3664#64 + 0#64
    bv_omega
  rw [eq]
  exact slice_inside _ _ _ c.stackValid (by change _ ≤ 3664; decide) (by decide)

end Crypto.BlsFp12CyclotomicPow.ARM64
