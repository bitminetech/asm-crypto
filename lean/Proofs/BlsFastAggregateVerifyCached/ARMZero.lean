import Proofs.BlsFastAggregateVerifyCached.Zero
import Proofs.BlsFastAggregateVerifyCached.ARMNext
import Proofs.BlsG1Double.ARMZeroTrace

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Scan

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)


open Crypto.BlsG1Double.ARM64 (testPair scanEvents pairAccesses observation)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def scanCode : List Instr :=
  [addImm .x12 .sp 96, .moveWide .W64 .MOVZ .x9 0#16 0] ++ (List.replicate 3 testPair).flatten

def compare : Instr := .addSubImm .W64 .SUBS .xzr .x9 0#12 false

def zeroTest := scanCode ++ [compare]

def scanned (s : State) := runDecoded scanCode s

structure ScanFacts (s : State) : Prop where
  reduced : (scanned s).readReg64 .x9 = (readWords s.mem (s.sp + 96#64)).orReduce
  memory : (scanned s).mem = s.mem
  stack : (scanned s).sp = s.sp
  stable : Shift.Stable s (scanned s)
  status : (scanned s).status = s.status
  pc : (scanned s).pc = s.pc + 44#64

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem scan_effect (s : State) (source : TableReads s.mem (s.sp + 96#64)) : ScanFacts s := by
  have a := source.first
  have b := source.second
  have c := source.third
  have d := source.fourth
  have e := source.fifth
  have f := source.sixth
  simp (config := {decide := true}) only [
    BitVec.add_assoc, BitVec.reduceAdd] at a b c d e f
  constructor <;> try unfold Shift.Stable
  all_goals
    simp (config := {decide := true}) [scanned, scanCode, testPair, addImm, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide, Arm64.execLdp, Arm64.execLogicalShift,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
      readWords, Words.orReduce, addWithCarry64_add, BitVec.add_assoc, BitVec.or_assoc, a, b, c, d, e, f]

private theorem zero_cmp (w : BitVec 64) :
    (Arm64.evalAddSub .W64 .SUBS w 0).2.map Arm64.PState.z = some (w == 0#64) := by
  have same : BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 w)) = w := by
    bv_kernel
  simp [Arm64.evalAddSub, Arm64.AddWithCarry64, same]


theorem compared_zero (s : State) (source : TableReads s.mem (s.sp + 96#64)) :
    (runDecoded zeroTest s).pstate.z = ((readWords s.mem (s.sp + 96#64)).value == 0) := by
  have scan := (scan_effect s source).reduced
  have z (w : Words) : (w.orReduce == 0#64) = (w.value == 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact zero_reduce w
  rw [zeroTest, run_append]
  change (Crypto.ChaCha20.ARM64.execute compare (scanned s)).pstate.z = _
  have compareFlag (t : State) :
      (Crypto.ChaCha20.ARM64.execute compare t).pstate.z = (t.readReg64 .x9 == 0#64) := by
    have h := zero_cmp (t.readReg64 .x9)
    change some (Arm64.AddWithCarry64 (t.readReg64 .x9) 18446744073709551615#64 true).2.z = _ at h
    change (Arm64.AddWithCarry64 (t.readReg64 .x9) 18446744073709551615#64 true).2.z = _
    exact Option.some.inj h
  rw [compareFlag, scan, z]


theorem zero_trace (s : Arm64.State) (reads : TableReads s.mem (s.sp+96#64)) :
    decodedEvents zeroTest s = scanEvents s.pc s.sp (s.sp+96#64) := by
  obtain ⟨a,b,c,d,e,f⟩ := reads
  simp (config := {decide := true}) only [BitVec.add_assoc,
    BitVec.reduceAdd] at a b c d e f
  simp (config := {decide := true}) [zeroTest, scanCode, compare, testPair, scanEvents, observation, pairAccesses,
    addImm, decodedEvents, instructionObservation, dataAccesses, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide, Arm64.execLdp, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.MemWidth.bytes,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.Memory.readSized, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPState,
    Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc, a,b,c,d,e,f]


def branch : Instr := .bCond .EQ 28#64

theorem checked : checkStraightLine program 588 (zeroTest ++ [branch]) = true := by decide +kernel

#print axioms scan_effect
#print axioms compared_zero
#print axioms zero_trace
#print axioms checked

end Crypto.BlsFastAggregateVerifyCached.ARM64.Scan
