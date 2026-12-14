import Proofs.BlsFp2MulStandard.RISCVClipped
import Proofs.BlsPsi.RISCVNegChild
import Models.BlsFpNegStandardImage
import Proofs.BlsFp12Frobenius.RISCVAddresses
import Proofs.BlsFp12Frobenius.RISCVRetirement
import Proofs.BlsFp12Frobenius.RISCVFragments
import Proofs.BlsFpNeg.RISCV64Result
import Proofs.BlsFpNeg.RISCV64Replay
import Proofs.BlsFp2MulStandard.RISCVComplete

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (Addr CPU Memory)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFp12Mul (whole)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)

def stack (s : CPU) : Region := ⟨s.reg 2#5 - 512#64, 512⟩
def child (s : CPU) : Region := slice (stack s) 0 304
def temporary (s : CPU) : Region := slice (stack s) 304 96
def spill (s : CPU) : Region := slice (stack s) 400 104

def negateSite (base : Addr) := base + BitVec.ofInt 64 riscvNegateDelta
def multiplySite (base : Addr) := base + BitVec.ofInt 64 riscvMultiplyDelta

inductive Image where
  | wrapper | negate | multiply (image : BlsFp2MulStandard.RISCV64.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .negate => BlsFpNeg.StandardImage.riscvInstructions
  | .multiply image => image.bytes

def Image.base (base : Addr) : Image → Addr
  | .wrapper => base
  | .negate => negateSite base
  | .multiply image => image.addr (CPU.mk (multiplySite base) (Vector.replicate 32 0) ⟨fun _ => none⟩)

def Image.region (base : Addr) (i : Image) : Region := ⟨i.base base, byteLength i.bytes + 2⟩

inductive Table where
  | powers | positions | pool (op : BlsFp2MulStandard.Operation) | negPool
  deriving DecidableEq

def Table.region (base : Addr) : Table → Region
  | .powers => ⟨RISCV64.powers base, 576⟩
  | .positions => ⟨RISCV64.positions base, 24⟩
  | .negPool => ⟨negateSite base + 264#64, 48⟩
  | .pool op => BlsFp2MulStandard.RISCV64.constants (CPU.mk (multiplySite base) (Vector.replicate 32 0) ⟨fun _ => none⟩) op

def parameters (base : Addr) (s : CPU) : BorrowScope where
  shared p := (∃ image : Image, (image.region base).Contains p) ∨
    (∃ t : Table, (t.region base).Contains p) ∨
    ((whole (input s)).Contains p ∧ ¬(whole (output s)).Contains p)
  exclusive p := (whole (output s)).Contains p ∨ (stack s).Contains p

abbrev Read (r : Region) (mem : Memory) := ∀ p, r.Contains p → mem.canRead p 1 = true
abbrev Write (r : Region) (mem : Memory) := ∀ p, r.Contains p → mem.canWrite p 1 = true

structure Images (base : Addr) (mem : Memory) : Prop where
  loaded : ∀ image : Image, Loaded image.bytes (image.base base) mem
  execute : ∀ image : Image, mem.canExec (image.base base) (image.region base).bytes = true

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  images : Images base cpu.mem
  even : ∀ image : Image, (image.base base).toNat % 2 = 0
  negateAligned : (negateSite base).toNat % 8 = 0
  permissions : ScopedPermissions (parameters base cpu) cpu.mem
  codeValid : ∀ image : Image, (image.region base).Valid
  tableValid : ∀ t : Table, (t.region base).Valid
  outputValid : (whole (output cpu)).Valid
  inputValid : (whole (input cpu)).Valid
  stackValid : (stack cpu).Valid
  stackCode : ∀ image : Image, (stack cpu).Disjoint (image.region base)
  stackInput : (stack cpu).Disjoint (whole (input cpu))
  stackOutput : (stack cpu).Disjoint (whole (output cpu))
  stackTable : ∀ t : Table, (stack cpu).Disjoint (t.region base)
  outputCode : ∀ image : Image, (whole (output cpu)).Disjoint (image.region base)
  outputTable : ∀ t : Table, (whole (output cpu)).Disjoint (t.region base)
  placement : (whole (output cpu)).Disjoint (whole (input cpu))
  inputRead : Read (whole (input cpu)) cpu.mem
  stackRead : Read (stack cpu) cpu.mem
  stackWrite : Write (stack cpu) cpu.mem
  tableRead : ∀ t : Table, Read (t.region base) cpu.mem
  outputWrite : Write (whole (output cpu)) cpu.mem
  reduced : ∀ i : Fin 6, (readFp2 cpu.mem (laneAddr (input cpu) i)).canonical
  powersValue : ∀ i : Fin 6, readFp2 cpu.mem (laneAddr (powers base) i) = table i
  offsets : ∀ i : Fin 6, IndexContents base cpu i
  negModulus : readWords cpu.mem (Table.region base .negPool).base = modulusWords
  poolAlign : ∀ op, (Table.region base (.pool op)).base.toNat % 8 = 0
  modulus : ∀ op, readWords cpu.mem (Table.region base (.pool op)).base = modulusWords
  inverse : cpu.mem.read64 ((Table.region base (.pool .multiply)).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  inputAligned : (input cpu).toNat % 8 = 0
  outputAligned : (output cpu).toNat % 8 = 0
  powersAligned : (powers base).toNat % 8 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0

end Crypto.BlsFp12Frobenius.RISCV64
