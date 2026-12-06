import Proofs.BlsG1Add.ARMSelectPair
import Proofs.BlsG1Add.Predicates
import Proofs.BlsG1Double.ARMZero
import Proofs.BlsFpSub.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State Reg Instr)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)

def logic (o : Arm64.LogicalOp) (d a b : Reg) : Instr :=
  .logicalShift .W64 o d a b .LSL 0

def isZero (src dst : Reg) : List Instr :=
  [compare src, .condSelect .W64 .CSINC dst .xzr .xzr .NE]

def equalityPair : List Instr :=
  [loadPair .x9 .x10 .x13, loadPair .x11 .x12 .x14,
   logic .EOR .x9 .x9 .x11, logic .EOR .x10 .x10 .x12,
   logic .ORR .x15 .x15 .x9, logic .ORR .x15 .x15 .x10]

def equalityScan (left right : BitVec 12) : List Instr :=
  [addImm .x13 .x3 left, addImm .x14 .x3 right, .moveWide .W64 .MOVZ .x15 0#16 0] ++
  (List.replicate 3 equalityPair).flatten

def equalityCheck (left right : BitVec 12) (dst : Reg) : List Instr :=
  equalityScan left right ++ isZero .x15 dst

def infinityScan (src : Reg) : List Instr :=
  [addImm .x12 src 96#12, .moveWide .W64 .MOVZ .x9 0#16 0] ++
  (List.replicate 3 BlsG1Double.ARM64.testPair).flatten

def infinityCheck (src dst : Reg) : List Instr := infinityScan src ++ isZero .x9 dst

def predicateCode : List Instr :=
  equalityCheck 192#12 240#12 .x4 ++ equalityCheck 96#12 144#12 .x5 ++
  infinityCheck .x1 .x6 ++ infinityCheck .x0 .x7

theorem predicate_sites :
    checkStraightLine selectProgram 8 (equalityCheck 192#12 240#12 .x4) = true ∧
    checkStraightLine selectProgram 100 (equalityCheck 96#12 144#12 .x5) = true ∧
    checkStraightLine selectProgram 192 (infinityCheck .x1 .x6) = true ∧
    checkStraightLine selectProgram 244 (infinityCheck .x0 .x7) = true := by
  decide +kernel

def boolWord (b : Bool) : Word := if b then 1#64 else 0#64

theorem zero_register (s : State) (src : Reg) (dst : BitVec 5) (writable : dst ≠ 31#5) :
    (runDecoded (isZero src (.gpr dst)) s).readReg64 (.gpr dst) = boolWord (s.readReg64 src == 0#64) := by
  have flag : (Arm64.AddWithCarry64 (s.readReg64 src) 18446744073709551615#64 true).2.z =
      (s.readReg64 src == 0#64) := by
    have same : BitVec.setWidth 64 (1#65 + (18446744073709551615#65 +
        BitVec.setWidth 65 (s.readReg64 src))) = s.readReg64 src := by bv_kernel
    simp [Arm64.AddWithCarry64, same]
  cases src <;>
    simp_all [isZero, compare, boolWord, runDecoded, Arm64.execInstWithSvc, Arm64.execCondSelect,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.ConditionHolds, State.readReg64, State.readReg,
      State.writeReg, State.writeReg64, State.setPState, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]
  rename_i r
  by_cases z : r = 31#5 <;> simp [z]

private theorem equality_scan (s : State) (left right : BitVec 12)
    (a : Reads s.mem (s.readReg64 .x3 + left.zeroExtend 64))
    (b : Reads s.mem (s.readReg64 .x3 + right.zeroExtend 64)) :
    (runDecoded (equalityScan left right) s).readReg64 .x15 =
      (xorWords (readWords s.mem (s.readReg64 .x3 + left.zeroExtend 64))
        (readWords s.mem (s.readReg64 .x3 + right.zeroExtend 64))).orReduce := by
  have a₀ := a 0
  have a₁ := a 1
  have a₂ := a 2
  have a₃ := a 3
  have a₄ := a 4
  have a₅ := a 5
  have b₀ := b 0
  have b₁ := b 1
  have b₂ := b 2
  have b₃ := b 3
  have b₄ := b 4
  have b₅ := b 5
  simp (config := {decide := true}) [State.readReg64, Arm64.RegFile.read, BitVec.add_assoc] at a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅
  simp (config := {decide := true}) [equalityScan, equalityPair, loadPair, addImm, logic,
    runDecoded, xorWords, Words.orReduce, readWords, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.execMoveWide, Arm64.execLdp, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, BitVec.add_assoc, BitVec.or_assoc, addWithCarry64_add,
    a₀, a₁, a₂, a₃, a₄, a₅, b₀, b₁, b₂, b₃, b₄, b₅]

theorem equality_result (s : State) (left right : BitVec 12) (dst : BitVec 5) (writable : dst ≠ 31#5)
    (a : Reads s.mem (s.readReg64 .x3 + left.zeroExtend 64))
    (b : Reads s.mem (s.readReg64 .x3 + right.zeroExtend 64)) :
    (runDecoded (equalityCheck left right (.gpr dst)) s).readReg64 (.gpr dst) =
      boolWord ((readWords s.mem (s.readReg64 .x3 + left.zeroExtend 64)).value ==
        (readWords s.mem (s.readReg64 .x3 + right.zeroExtend 64)).value) := by
  rw [equalityCheck, Crypto.Poly1305.ARM64.run_append, zero_register _ _ _ writable,
    equality_scan s left right a b]
  exact congrArg boolWord (equality_reduce _ _)

end Crypto.BlsG1Add.ARM64
