import Proofs.BlsFp12Frobenius.ARMCode
import Proofs.BlsFp12Frobenius.Memory
import Proofs.BlsFp6Mul.ARMInvocation
import Proofs.Poly1305.ARM64Linked

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (routineImage)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Mul (whole)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.Kzg.FrMul (pack)

def output (s : Arm64.State) : Word := s.readReg64 .x1
def input (s : Arm64.State) : Word := s.readReg64 .x0
def scratch (s : Arm64.State) : Word := s.sp - 192#64
def stack (s : Arm64.State) : Region := ⟨s.sp - 576#64, 576⟩
def child (s : Arm64.State) : Region := slice (stack s) 0 384
def spill (s : Arm64.State) : Region := slice (stack s) 480 96

inductive Image where
  | wrapper | negate | multiply
  deriving DecidableEq

def negateBase (base : Word) := base + BitVec.ofInt 64 arm64NegateDelta
def multiplyBase (base : Word) := base + BitVec.ofInt 64 arm64MultiplyDelta

def Image.program (image : Image) (base : Word) : Arm64.Program :=
  match image with
  | .wrapper => routineImage arm64Instructions base
  | .negate => BlsFpNeg.ARM64.Standard.Actual.image (negateBase base)
  | .multiply => BlsFp2MulStandard.ARM64.image (multiplyBase base)

def Image.region (image : Image) (base : Word) : Region :=
  match image with
  | .wrapper => ⟨base, 172⟩
  | .negate => BlsFpNeg.ARM64.Standard.Actual.imageRegion (negateBase base)
  | .multiply => BlsFp2MulStandard.ARM64.codeRegion (multiplyBase base)

def powers (base : Word) : Region := ⟨base + BitVec.ofInt 64 arm64PowersDelta, 576⟩
def positions (base : Word) : Region := ⟨base + BitVec.ofInt 64 arm64PositionsDelta, 24⟩
def constants (base : Word) : Region := BlsFp2MulStandard.ARM64.constants (multiplyBase base)
def negPool (base : Word) : Region := ⟨negateBase base + 136#64, 48⟩
def squared (base : Word) : Region := BlsFp2MulStandard.ARM64.squared (multiplyBase base)
def positionAddr (base : Word) (i : Fin 6) := (positions base).base + BitVec.ofNat 64 (4 * i.val)

inductive Table where
  | powers | positions | modulus | negPool | squared
  deriving DecidableEq

def Table.region (base : Word) : Table → Region
  | .powers => ARM64.powers base
  | .positions => ARM64.positions base
  | .negPool => ARM64.negPool base
  | .modulus => constants base
  | .squared => ARM64.squared base

def parameters (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (∃ image : Image, (image.region base).Contains p) ∨
    (∃ t : Table, (t.region base).Contains p) ∨
    ((whole (input s)).Contains p ∧ ¬(whole (output s)).Contains p)
  exclusive p := (whole (output s)).Contains p ∨ (stack s).Contains p

structure Resources (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  placed : ∀ image : Image, (image.program base).CodeLoaded cpu.mem
  codeValid : ∀ image : Image, (image.region base).Valid
  tablesValid : ∀ t : Table, (t.region base).Valid
  stackValid : (stack cpu).Valid
  inputValid : (whole (input cpu)).Valid
  outputValid : (whole (output cpu)).Valid
  stackCode : ∀ image : Image, (stack cpu).Disjoint (image.region base)
  stackInput : (stack cpu).Disjoint (whole (input cpu))
  stackOutput : (stack cpu).Disjoint (whole (output cpu))
  stackTable : ∀ t : Table, (stack cpu).Disjoint (t.region base)
  outputCode : ∀ image : Image, (whole (output cpu)).Disjoint (image.region base)
  outputTable : ∀ t : Table, (whole (output cpu)).Disjoint (t.region base)
  placement : (whole (output cpu)).Disjoint (whole (input cpu))
  canonical : ∀ i : Fin 6, (readFp2 cpu.mem (laneAddr (input cpu) i)).canonical
  tableWords : ∀ i : Fin 6, readFp2 cpu.mem (laneAddr (powers base).base i) = table i
  offsets : ∀ i : Fin 6, cpu.mem.read16 (positionAddr base i) = BitVec.ofNat 16 (96 * i.val)
  degrees : ∀ i : Fin 6, cpu.mem.read16 (positionAddr base i + 2#64) = BitVec.ofNat 16 (degree i).val
  negValue : pack (Crypto.BlsFp2Mul.ARM64.readWords cpu.mem (negPool base).base 6) = BlsFpNeg.modulus
  modulusValue : pack (Crypto.BlsFp2Mul.ARM64.readWords cpu.mem (constants base).base 6) = BlsFpNeg.modulus
  inverseValue : cpu.mem.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  squareValue : pack (Crypto.BlsFp2Mul.ARM64.readWords cpu.mem (squared base).base 12) =
    BlsFpNeg.modulus * BlsFpNeg.modulus
  readTable : ∀ (t : Table) p, (t.region base).Contains p → cpu.mem.canRead p 1 = true
  readInput : ∀ p, (whole (input cpu)).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stack cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stack cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (whole (output cpu)).Contains p → cpu.mem.canWrite p 1 = true
  stackAligned : cpu.spAligned = true
  saveAligned : (cpu.sp - 96#64) &&& 15#64 = 0
  workAligned : (scratch cpu).toNat % 16 = 0
  powersAligned : (powers base).base.toNat % 8 = 0
  constantsAligned : (constants base).base.toNat % 8 = 0
  inputAligned : (input cpu).toNat % 8 = 0
  outputAligned : (output cpu).toNat % 8 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0

structure Invocation (base : Word) extends Resources base where
  permissionScope : ScopedPermissions (parameters base cpu) cpu.mem

end Crypto.BlsFp12Frobenius.ARM64
