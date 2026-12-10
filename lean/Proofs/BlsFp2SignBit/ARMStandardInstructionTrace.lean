import Proofs.BlsFp2SignBit.ARMStandardFinish
import Proofs.Poly1305.ARM64AeadTraceFragments

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (stepEvents traceReads traceWrites nextEvent)
open Crypto.BlsFpMul.ARM64 (TableReads)

def scanEvents (pc sp high : Word) : List InstructionObservation :=
  stepEvents pc sp [[], [], traceReads high [0, 8], [], [], traceReads high [16, 24], [], [],
    traceReads high [32, 40], [], []]

def emitEvents (pc sp out : Word) : List InstructionObservation :=
  stepEvents pc sp [[], traceReads sp [96], traceReads sp [104], [], traceWrites out [0]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem scan_observes (s : State) (source : TableReads s.mem (s.readReg64 .x20 + 48#64)) :
    decodedEvents scanCode s = scanEvents s.pc s.sp (s.readReg64 .x20 + 48#64) := by
  have a := source.first
  have b := source.second
  have c := source.third
  have d := source.fourth
  have e := source.fifth
  have f := source.sixth
  simp (config := {decide := true}) only [State.readReg64, Arm64.Reg.x20, Arm64.RegFile.read,
    BitVec.reduceBEq, if_false, BitVec.add_assoc, BitVec.reduceAdd] at a b c d e f
  simp (config := {decide := true}) [scanCode, foldPair, scanEvents, decodedEvents, stepEvents, nextEvent,
    instructionObservation, dataAccesses, traceReads, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.execLdp, Arm64.execMoveWide, Arm64.execLogicalShift, Arm64.evalAddSub, Arm64.evalLogical,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.shiftVal, Arm64.shift64, Arm64.Memory.readSized, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x20,
    addWithCarry64_add, BitVec.add_assoc, a, b, c, d, e, f]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 9000000 in
theorem emit_observes (s : State) (aligned : s.spAligned = true)
    (first : s.mem.canRead (s.sp + 96#64) 8 = true) (second : s.mem.canRead (s.sp + 104#64) 8 = true)
    (store : s.mem.canWrite (s.readReg64 .x19) 8 = true) :
    decodedEvents emitCode s = emitEvents s.pc s.sp (s.readReg64 .x19) := by
  simp only [State.spAligned] at aligned
  simp (config := {decide := true}) only [State.readReg64, Arm64.Reg.x19, Arm64.RegFile.read,
    BitVec.reduceBEq, if_false] at store
  simp (config := {decide := true}) [emitCode, emitEvents, decodedEvents, stepEvents, nextEvent,
    instructionObservation, dataAccesses, traceReads, traceWrites, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.execLdr, Arm64.execStr, Arm64.execCondSelect, Arm64.ConditionHolds,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, State.readReg, State.writeReg, State.readReg64,
    State.writeReg64, State.advancePC, State.setPC, State.setPState, State.setMem, State.spAligned,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
    Arm64.Reg.x19, Arm64.Reg.xzr, aligned, first, second, store, BitVec.add_assoc, Arm64.evalAddSub]

theorem selects_observations (s : State) (g : SelectGrants s) :
    decodedEvents selectSign s = scanEvents s.pc s.sp (s.readReg64 .x20 + 48#64) ++
      emitEvents (s.pc + 44#64) s.sp (s.readReg64 .x19) := by
  have scan := scan_effect s g.upper
  have aligned : (scanned s).spAligned = true := by
    unfold State.spAligned
    rw [scan.stack]
    exact g.aligned
  have outcome := emit_observes (scanned s) aligned
    (by rw [scan.stack, scan.memory]; exact g.lowerSign)
    (by rw [scan.stack, scan.memory]; exact g.upperSign)
    (by rw [scan.memory, scan.output]; exact g.out)
  rw [select_split, decodedEvents_append, scan_observes s g.upper]
  change _ ++ decodedEvents emitCode (scanned s) = _
  rw [outcome, scan.pc, scan.stack, scan.output]

end Crypto.BlsFp2SignBit.ARM64.StandardCall
