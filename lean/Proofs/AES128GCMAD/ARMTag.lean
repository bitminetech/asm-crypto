import Proofs.AES128GCMAD.Code
import Proofs.Poly1305.ARM64Replay
import Proofs.Poly1305.ARM64AeadTraceFragments

namespace Crypto.AES128GCMAD.ARM64

open Arm64
open Crypto.ARM64.Imported (addWithCarry64_add runDecoded InstructionObservation instructionObservation dataAccesses)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage stepEvents nextEvent traceReads branchEvent run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ChaCha20.ARM64 (execute)

private def xor (dst lhs rhs : Reg) : Instr := .logicalShift .W64 .EOR dst lhs rhs .LSL 0

def tagDifference : List Instr :=
  [.addSubShift .W64 .ADD .x11 .x25 .x24 .LSL 0,
   .ldp .W64 false .x12 .x13 (.Offset .x11 0#64),
   xor .x9 .x9 .x12, xor .x10 .x10 .x13, .logicalShift .W64 .ORR .x9 .x9 .x10 .LSL 0,
   .moveWide .W64 .MOVZ .x0 3#16 0]

def tagBranch : Instr := .cbz .W64 true .x9 48#64

theorem tag_layout : checkStraightLine (routineImage instructions) 0x140 (tagDifference ++ [tagBranch]) = true := by
  decide +kernel

def tagAddress (s : State) : BitVec 64 := s.readReg64 .x25 + s.readReg64 .x24

def tagDiff (s : State) : BitVec 64 :=
  (s.readReg64 .x9 ^^^ s.mem.read64 (tagAddress s)) |||
    (s.readReg64 .x10 ^^^ s.mem.read64 (tagAddress s + 8#64))

set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
theorem tag_diff_effect (s : State)
    (lo : s.mem.canRead (tagAddress s) 8 = true)
    (hi : s.mem.canRead (tagAddress s + 8#64) 8 = true) :
    let out := runDecoded tagDifference s
    out.readReg64 .x9 = tagDiff s ∧ out.readReg64 .x0 = 3#64 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.pc = s.pc + 24#64 ∧ out.status = s.status := by
  simp only [tagAddress, Reg.x25, Reg.x24, BitVec.add_assoc] at lo hi
  simp (config := {decide := true}) [tagDifference, tagDiff, tagAddress, xor, runDecoded,
    execInstWithSvc, execLdp, execMoveWide, evalAddSub, evalLogical, evalAddrMode, checkAddrSPAligned,
    AddrMode.baseReg, checkRegSPAligned, State.readReg, State.writeReg, Memory.readSized, shiftVal,
    shift64, Reg.x0, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x24, Reg.x25, addWithCarry64_add, lo, hi, BitVec.add_assoc]

theorem tag_gate_effect (s : State)
    (lo : s.mem.canRead (tagAddress s) 8 = true)
    (hi : s.mem.canRead (tagAddress s + 8#64) 8 = true) :
    let out := runDecoded [tagBranch] (runDecoded tagDifference s)
    out.pc = s.pc + (if tagDiff s = 0#64 then 28#64 else 72#64) ∧
      out.readReg64 .x0 = 3#64 ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  let body := runDecoded tagDifference s
  have effect : body.readReg64 .x9 = tagDiff s ∧ body.readReg64 .x0 = 3#64 ∧
      body.mem = s.mem ∧ body.sp = s.sp ∧ body.pc = s.pc + 24#64 ∧ body.status = s.status :=
    tag_diff_effect s lo hi
  obtain ⟨diff, code, memory, stack, pc, status⟩ := effect
  change let out := runDecoded [tagBranch] body
    out.pc = s.pc + (if tagDiff s = 0#64 then 28#64 else 72#64) ∧
      out.readReg64 .x0 = 3#64 ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status
  by_cases matched : tagDiff s = 0#64
  · have zero := diff.trans matched
    simp [tagBranch, runDecoded, execInstWithSvc, State.readReg, zero, matched, code, memory,
      stack, pc, status, BitVec.add_assoc, BitVec.reduceAdd]
  · have nonzero : body.readReg64 .x9 ≠ 0#64 := fun h => matched (diff.symm.trans h)
    simp [tagBranch, runDecoded, execInstWithSvc, State.readReg, nonzero, matched, code, memory,
      stack, pc, status, BitVec.add_assoc, BitVec.reduceAdd]

def tagTestEvents (pc sp address target : BitVec 64) : List InstructionObservation :=
  stepEvents pc sp [[], traceReads address [0#64, 8#64], [], [], [], []] ++ [branchEvent (pc + 24#64) sp target]

set_option maxRecDepth 10500 in
set_option maxHeartbeats 4500000 in
private theorem tag_diff_trace (s : State)
    (lo : s.mem.canRead (tagAddress s) 8 = true) (hi : s.mem.canRead (tagAddress s + 8#64) 8 = true) :
    decodedEvents tagDifference s = stepEvents s.pc s.sp [[], traceReads (tagAddress s) [0#64, 8#64], [], [], [], []] := by
  simp only [tagAddress, Reg.x25, Reg.x24, BitVec.add_assoc] at lo hi
  simp (config := {decide := true}) [tagDifference, tagAddress, xor, decodedEvents, stepEvents, nextEvent, traceReads,
    instructionObservation, dataAccesses, execInstWithSvc, execLdp, execMoveWide, evalAddSub, evalLogical, evalAddrMode,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, State.readReg, State.writeReg, Memory.readSized, shiftVal,
    shift64, MemWidth.bytes, Reg.x0, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x24, Reg.x25,
    addWithCarry64_add, lo, hi, BitVec.add_assoc]

set_option maxRecDepth 10500 in
set_option maxHeartbeats 3000000 in
theorem tag_gate_trace (s : State)
    (lo : s.mem.canRead (tagAddress s) 8 = true) (hi : s.mem.canRead (tagAddress s + 8#64) 8 = true) :
    decodedEvents (tagDifference ++ [tagBranch]) s = tagTestEvents s.pc s.sp (tagAddress s)
      (runDecoded (tagDifference ++ [tagBranch]) s).pc := by
  let compared := runDecoded tagDifference s
  obtain ⟨_, _, _, stack, pc, _⟩ := tag_diff_effect s lo hi
  have afterSp : (execute tagBranch compared).sp = compared.sp :=
    (tag_gate_effect s lo hi).2.2.2.1.trans stack.symm
  rw [tagTestEvents, decodedEvents_append, tag_diff_trace s lo hi, run_append]
  congr 1
  change [InstructionObservation.mk compared.pc (execute tagBranch compared).pc compared.sp (execute tagBranch compared).sp []] = _
  rw [afterSp, pc, stack]
  rfl

end Crypto.AES128GCMAD.ARM64
