import Proofs.BlsFpFromBytes64.RISCVZero
import Proofs.BlsFpFromBytes64.LoadMemory
import Proofs.BlsFpMul.RISCVStandardEqual
import Proofs.BlsFpAdd.RISCVStandardEqual
import Proofs.RISCV64.Generated.SailBlsFpFromBytes64Decode

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.Keccak256 (byteLength)

inductive Image where
  | wrapper
  | mul
  | add

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .mul => BlsFpMul.Standard.riscvInstructions
  | .add => BlsFpAdd.StandardImage.riscvInstructions

def Image.address (base : Addr) : Image → Addr
  | .wrapper => base
  | .mul => base + BitVec.ofInt 64 riscvMulDelta
  | .add => base + BitVec.ofInt 64 riscvAddDelta

def imageRegion (base : Addr) (image : Image) : Region :=
  ⟨image.address base, byteLength image.bytes + 2⟩

inductive Table where
  | mulModulus
  | addModulus
  | radixSquared
  | radixCubed

def tableRegion (base : Addr) : Table → Region
  | .mulModulus => ⟨Image.mul.address base + BitVec.ofNat 64 BlsFpMul.Standard.riscvModulusOffset, 56⟩
  | .addModulus => BlsFpAdd.RISCV64.Standard.modulusRegion (Image.add.address base)
  | .radixSquared => ⟨base + BitVec.ofInt 64 riscvRadixSquaredDelta, 48⟩
  | .radixCubed => ⟨base + BitVec.ofInt 64 riscvRadixCubedDelta, 48⟩

def input (s : CPU) : Region := ⟨s.reg 10, 64⟩
def output (s : CPU) : Region := ⟨s.reg 11, 48⟩
def stack (s : CPU) : Region := stackRegion (s.reg 2) 336
def localArea (s : CPU) : Region := regionSlice (stack s) 80 144
def savedArea (s : CPU) : Region := regionSlice (stack s) 224 104

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p := (∃ im, (imageRegion base im).Contains p) ∨
    (∃ table, (tableRegion base table).Contains p) ∨ (input s).Contains p
  exclusive p := (output s).Contains p ∨ (stack s).Contains p

structure Caller (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  baseAligned : base.toNat % 2 = 0
  loaded : ∀ (im : Image), Loaded im.bytes (im.address base) cpu.mem
  executable : ∀ (im : Image), cpu.mem.canExec (im.address base) (byteLength im.bytes + 2) = true
  inputValid : (input cpu).Valid
  outputValid : (output cpu).Valid
  stackValid : (stack cpu).Valid
  codeValid : ∀ i, (imageRegion base i).Valid
  tableValid : ∀ t, (tableRegion base t).Valid
  stackInput : (stack cpu).Disjoint (input cpu)
  stackOutput : (stack cpu).Disjoint (output cpu)
  stackCode : ∀ i, (stack cpu).Disjoint (imageRegion base i)
  stackTable : ∀ t, (stack cpu).Disjoint (tableRegion base t)
  outputInput : (output cpu).Disjoint (input cpu)
  outputCode : ∀ i, (output cpu).Disjoint (imageRegion base i)
  outputTable : ∀ t, (output cpu).Disjoint (tableRegion base t)
  readInput : ∀ p, (input cpu).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stack cpu).Contains p → cpu.mem.canRead p 1 = true
  readTable : ∀ t p, (tableRegion base t).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (output cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeStack : ∀ p, (stack cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputAligned : (output cpu).base.toNat % 8 = 0
  tableAligned : ∀ t, (tableRegion base t).base.toNat % 8 = 0
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  mulModulus : readLimbs cpu.mem (tableRegion base .mulModulus).base = Crypto.BlsFpNeg.modulusWords
  mulInverse : cpu.mem.read64 ((tableRegion base .mulModulus).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addModulus : readLimbs cpu.mem (tableRegion base .addModulus).base = Crypto.BlsFpNeg.modulusWords
  squaredValue : (readLimbs cpu.mem (tableRegion base .radixSquared).base).value = radixSquared
  cubedValue : (readLimbs cpu.mem (tableRegion base .radixCubed).base).value = radixCubed

structure Invocation (base : Addr) extends Caller base where
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

end Crypto.BlsFpFromBytes64.RISCV64
