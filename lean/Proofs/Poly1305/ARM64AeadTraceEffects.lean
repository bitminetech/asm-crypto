import Proofs.Poly1305.ARM64AeadTraceFragments
import Proofs.Poly1305.ARM64AeadOutput

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9200000 in
theorem lengths_arg_events (s : Arm64.State) (count : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true)
    (low : s.mem.canWrite (s.sp + 128#64) 8 = true) (high : s.mem.canWrite (s.sp + 136#64) 8 = true)
    (ctrlLow : s.mem.canWrite s.sp 8 = true) (ctrlHigh : s.mem.canWrite (s.sp + 8#64) 8 = true) :
    decodedEvents aeadLengthsArgs s = stepEvents s.pc s.sp
      [traceReads (s.readReg64 .x22) [16#64], [], traceWrites s.sp [128#64, 136#64], [], [], [], [],
        [], traceWrites s.sp [0#64, 8#64], []] := by
  simp only [aeadLengthsArgs, aeadControlArgs]
  trace_aead
  all_goals simp_all [BitVec.add_assoc, canWrite_write64]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9200000 in
theorem open_output_events (s : Arm64.State) (low : s.mem.canWrite (s.readReg64 .x23 + 8#64) 8 = true)
    (high : s.mem.canWrite (s.readReg64 .x23 + 16#64) 8 = true) :
    decodedEvents openOutput s = stepEvents s.pc s.sp
      [[], traceWrites (s.readReg64 .x23) [8#64], traceWrites (s.readReg64 .x23) [16#64], []] := by
  simp only [openOutput]
  trace_aead
  all_goals simp_all [BitVec.add_assoc, Arm64.Memory.canWrite, Arm64.Memory.allPerm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem seal_output_events (s : Arm64.State)
    (readyLow : s.mem.canRead (s.sp + 144#64) 8 = true)
    (readyHigh : s.mem.canRead (s.sp + 152#64) 8 = true)
    (targetLow : s.mem.canWrite (sealTagTarget s) 8 = true)
    (targetHigh : s.mem.canWrite (sealTagTarget s + 8#64) 8 = true)
    (offset : s.mem.canWrite (s.readReg64 .x23 + 8#64) 8 = true)
    (count : s.mem.canWrite (s.readReg64 .x23 + 16#64) 8 = true) :
    decodedEvents sealOutput s = stepEvents s.pc s.sp
      [[], traceReads s.sp [144#64, 152#64], [], traceWrites (sealTagTarget s) [0#64],
       traceWrites (sealTagTarget s) [8#64], [], traceWrites (s.readReg64 .x23) [8#64], [],
       traceWrites (s.readReg64 .x23) [16#64], []] := by
  simp only [sealTagTarget, Arm64.Reg.x25, Arm64.Reg.x24, BitVec.add_assoc] at targetLow targetHigh
  simp (config := {decide := true}) [sealOutput, sealTagTarget, decodedEvents, stepEvents, traceReads, traceWrites, nextEvent,
    instructionObservation, dataAccesses, macAdd, addImm, setReg, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStr, Arm64.execMoveWide,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x23, Arm64.Reg.x24,
    Arm64.Reg.x25, Arm64.shiftVal, Arm64.shift64, addWithCarry64_add, canWrite_write64, readyLow, readyHigh,
    targetLow, targetHigh, offset, count, BitVec.add_assoc, BitVec.reduceAdd]

private def verifyPrefix : List Arm64.Instr :=
  [addImm .x9 .sp 144, .ldp .W64 false .x9 .x10 (.Offset .x9 0),
   .addSubShift .W64 .ADD .x11 .x25 .x24 .LSL 0,
   readWord .x12 .x11 0, readWord .x13 .x11 8,
   .logicalShift .W64 .EOR .x9 .x9 .x12 .LSL 0,
   .logicalShift .W64 .EOR .x10 .x10 .x13 .LSL 0,
   .logicalShift .W64 .ORR .x9 .x9 .x10 .LSL 0, setReg .x0 6]

macro "verify_eval" : tactic => `(tactic|
  simp (config := {decide := true}) [verifyPrefix, runDecoded, decodedEvents, stepEvents, nextEvent,
    traceReads, instructionObservation, dataAccesses, addImm, readWord, setReg,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLdp, Arm64.execLdr, Arm64.execMoveWide,
    Arm64.evalAddSub, Arm64.evalLogical, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.Memory.readSized, Arm64.shiftVal, Arm64.shift64, addWithCarry64_add, Arm64.Reg.x0,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x24,
    Arm64.Reg.x25, BitVec.add_assoc, BitVec.reduceAdd, *])

private theorem tag_branch_stack (s : Arm64.State) :
    (runDecoded [.cbz .W64 true .x9 60#64] s).sp = s.sp := by
  simp only [runDecoded, Arm64.execInstWithSvc]
  repeat' split
  all_goals rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem verify_tag_events (s : Arm64.State)
    (scratchLo : s.mem.canRead (s.sp + 144#64) 8 = true) (scratchHi : s.mem.canRead (s.sp + 152#64) 8 = true)
    (tagLo : s.mem.canRead (s.readReg64 .x25 + s.readReg64 .x24) 8 = true)
    (tagHi : s.mem.canRead (s.readReg64 .x25 + s.readReg64 .x24 + 8#64) 8 = true) :
    decodedEvents verifyTag s =
      stepEvents s.pc s.sp [[], traceReads s.sp [144#64, 152#64], [],
        traceReads (s.readReg64 .x25 + s.readReg64 .x24) [0#64],
        traceReads (s.readReg64 .x25 + s.readReg64 .x24) [8#64], [], [], [], []] ++
      [branchEvent (s.pc + 36#64) s.sp (runDecoded verifyTag s).pc] := by
  rw [BitVec.add_assoc] at tagHi
  let body := runDecoded verifyPrefix s
  let j : Arm64.Instr := .cbz .W64 true .x9 60#64
  have head : decodedEvents verifyPrefix s = stepEvents s.pc s.sp [[], traceReads s.sp [144#64, 152#64], [],
      traceReads (s.readReg64 .x25 + s.readReg64 .x24) [0#64],
      traceReads (s.readReg64 .x25 + s.readReg64 .x24) [8#64], [], [], [], []] := by verify_eval
  have pc : body.pc = s.pc + 36#64 := by dsimp only [body]; verify_eval
  have sp : body.sp = s.sp := by dsimp only [body]; verify_eval
  have after : (runDecoded [j] body).sp = body.sp := tag_branch_stack body
  have form : verifyTag = verifyPrefix ++ [j] := rfl
  rw [form, decodedEvents_append, run_append, head]
  congr 1
  change [InstructionObservation.mk body.pc (runDecoded [j] body).pc body.sp (runDecoded [j] body).sp []] = _
  rw [after, pc, sp]
  rfl

end Crypto.Poly1305.ARM64
