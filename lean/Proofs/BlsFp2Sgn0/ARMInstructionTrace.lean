import Proofs.BlsFp2Sgn0.ARMFinish
import Proofs.Poly1305.ARM64AeadTraceFragments

namespace Crypto.BlsFp2Sgn0.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (stepEvents traceReads traceWrites nextEvent)
open Crypto.BlsFpMul.ARM64 (TableReads)

def middleEvents (pc sp : Word) : List InstructionObservation :=
  stepEvents pc sp [traceReads sp [0], [], [], [], traceReads sp [0, 8], [], [],
    traceReads sp [16, 24], [], [], traceReads sp [32, 40], [], [], [], [], [], []]

def resultEvents (pc sp out : Word) : List InstructionObservation :=
  stepEvents pc sp [traceReads sp [0], [], [], traceWrites out [0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 14000000 in
theorem middle_observes (s : State) (aligned : s.spAligned = true) (grant : TableReads s.mem s.sp) :
    decodedEvents beforeSecond s = middleEvents s.pc s.sp := by
  have a := grant.first
  have b := grant.second
  have c := grant.third
  have d := grant.fourth
  have e := grant.fifth
  have f := grant.sixth
  simp only [State.spAligned] at aligned
  simp (config := {decide := true}) [beforeSecond, arguments, foldPair, middleEvents, decodedEvents,
    stepEvents, nextEvent, instructionObservation, dataAccesses, traceReads, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.execLdr, Arm64.execLdp, Arm64.execMoveWide, Arm64.execLogicalShift,
    Arm64.execLogicalImm, Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.evalAddSub, Arm64.evalLogical,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.shiftVal, Arm64.shift64, Arm64.Memory.readSized, State.readReg, State.writeReg, State.setPState,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, State.spAligned, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
    Arm64.Reg.x12, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.xzr,
    addWithCarry64_add, BitVec.add_assoc, aligned, a, b, c, d, e, f]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
theorem emit_observes (s : State) (aligned : s.spAligned = true) (read : s.mem.canRead s.sp 8 = true)
    (store : s.mem.canWrite (s.readReg64 .x19) 8 = true) :
    decodedEvents emit s = resultEvents s.pc s.sp (s.readReg64 .x19) := by
  simp only [State.spAligned] at aligned
  simp (config := {decide := true}) only [State.readReg64, Arm64.Reg.x19, Arm64.RegFile.read,
    BitVec.reduceBEq, if_false] at store
  simp (config := {decide := true}) [emit, resultEvents, decodedEvents, stepEvents, nextEvent,
    instructionObservation, dataAccesses, traceReads, traceWrites, Arm64.execInstWithSvc, Arm64.execLdr,
    Arm64.execStr, Arm64.execLogicalShift, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, State.setMem, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.advancePC, State.setPC, State.spAligned, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x19, Arm64.Reg.x21, Arm64.Reg.x22, BitVec.add_assoc,
    aligned, read, store]

end Crypto.BlsFp2Sgn0.ARM64
