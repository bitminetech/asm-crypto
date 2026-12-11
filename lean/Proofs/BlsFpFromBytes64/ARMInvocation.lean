import Proofs.BlsFpFromBytes64.ARMCode
import Proofs.BlsFpFromBytes64.Encoding
import Proofs.BlsFpMul.ARMStandardEqual
import Proofs.BlsFpAdd.ARMStandardEqual
import Proofs.ARM64.LinkedExecution
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.BlsFpFromBytes64.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.ARM64 (routineImage)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

inductive Image where
  | wrapper
  | mul
  | add

def mulBase (base : Word) : Word := base + BitVec.ofInt 64 arm64MulDelta
def addBase (base : Word) : Word := base + BitVec.ofInt 64 arm64AddDelta

def imageAt (base : Word) : Image → Arm64.Program
  | .wrapper => routineImage arm64Instructions base
  | .mul => Crypto.BlsFpMul.ARM64.StandardPublic.program (mulBase base)
  | .add => Crypto.BlsFpAdd.ARM64.Standard.program (addBase base)

def imageRegion (base : Word) : Image → Region
  | .wrapper => ⟨base, 200⟩
  | .mul => Crypto.BlsFpMul.ARM64.StandardCall.imageRegion (mulBase base)
  | .add => Crypto.BlsFpAdd.ARM64.Standard.imageRegion (addBase base)

inductive Table where
  | mulModulus
  | addModulus
  | radixSquared
  | radixCubed

def tableRegion (base : Word) : Table → Region
  | .mulModulus => Crypto.BlsFpMul.ARM64.StandardCall.modulusRegion (mulBase base)
  | .addModulus => Crypto.BlsFpAdd.ARM64.Standard.modulusRegion (addBase base)
  | .radixSquared => ⟨base + BitVec.ofInt 64 arm64RadixSquaredDelta, 48⟩
  | .radixCubed => ⟨base + BitVec.ofInt 64 arm64RadixCubedDelta, 48⟩

def input (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 64⟩
def output (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 48⟩
def stack (s : Arm64.State) : Region := stackRegion s.sp 272
def low (s : Arm64.State) : Region := regionSlice (stack s) 32 48
def high (s : Arm64.State) : Region := regionSlice (stack s) 80 48
def intermediate (s : Arm64.State) : Region := regionSlice (stack s) 128 48
def saved (s : Arm64.State) : Region := regionSlice (stack s) 176 96
def mulStack (s : Arm64.State) : Region := regionSlice (stack s) 0 32

def scopeAt (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (∃ image : Image, (imageRegion base image).Contains p) ∨
    (∃ table : Table, (tableRegion base table).Contains p) ∨ (input s).Contains p
  exclusive p := (output s).Contains p ∨ (stack s).Contains p

structure Caller (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  alignedPC : base.toNat % 4 = 0
  loaded : ∀ image, (imageAt base image).CodeLoaded cpu.mem
  inputValid : (input cpu).Valid
  outputValid : (output cpu).Valid
  stackValid : (stack cpu).Valid
  codeValid : ∀ image, (imageRegion base image).Valid
  tableValid : ∀ table, (tableRegion base table).Valid
  stackInput : (stack cpu).Disjoint (input cpu)
  stackOutput : (stack cpu).Disjoint (output cpu)
  stackCode : ∀ image, (stack cpu).Disjoint (imageRegion base image)
  stackTable : ∀ table, (stack cpu).Disjoint (tableRegion base table)
  outputInput : (output cpu).Disjoint (input cpu)
  outputCode : ∀ image, (output cpu).Disjoint (imageRegion base image)
  outputTable : ∀ table, (output cpu).Disjoint (tableRegion base table)
  inputRead : ∀ p, (input cpu).Contains p → cpu.mem.canRead p 1 = true
  tableRead : ∀ t p, (tableRegion base t).Contains p → cpu.mem.canRead p 1 = true
  outputWrite : ∀ p, (output cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackRead : ∀ p, (stack cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (stack cpu).Contains p → cpu.mem.canWrite p 1 = true
  alignedOutput : (output cpu).base.toNat % 8 = 0
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedTable : ∀ t, (tableRegion base t).base.toNat % 8 = 0
  mulModulus : readWords cpu.mem (tableRegion base .mulModulus).base = Crypto.BlsFpNeg.modulusWords
  mulInverse : cpu.mem.read64 ((tableRegion base .mulModulus).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addModulus : readWords cpu.mem (tableRegion base .addModulus).base = Crypto.BlsFpNeg.modulusWords
  squaredValue : (readWords cpu.mem (tableRegion base .radixSquared).base).value = radixSquared
  cubedValue : (readWords cpu.mem (tableRegion base .radixCubed).base).value = radixCubed

structure Invocation (base : Word) extends Caller base where
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

def Caller.Environment {base : Word} (c : Caller base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

theorem low_address (s : Arm64.State) : (low s).base = s.sp - 240#64 := by
  rw [low, stack, stackRegion_slice _ _ _ _ (by decide)]

theorem saved_address (s : Arm64.State) : (saved s).base = s.sp - 96#64 := by
  rw [saved, stack, stackRegion_slice _ _ _ _ (by decide)]

theorem low_valid {base : Word} (c : Invocation base) : (low c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid (by change _ ≤ 272; decide)

theorem high_valid {base : Word} (c : Invocation base) : (high c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid (by change _ ≤ 272; decide)

theorem intermediate_valid {base : Word} (c : Invocation base) : (intermediate c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid (by change _ ≤ 272; decide)

theorem saved_valid {base : Word} (c : Invocation base) : (saved c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid (by change _ ≤ 272; decide)

theorem low_high_disjoint {base : Word} (c : Invocation base) : (low c.cpu).Disjoint (high c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change _ ≤ 272; decide)

theorem low_intermediate_disjoint {base : Word} (c : Invocation base) :
    (low c.cpu).Disjoint (intermediate c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change _ ≤ 272; decide)

end Crypto.BlsFpFromBytes64.ARM64
