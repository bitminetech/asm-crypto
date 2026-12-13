import Proofs.Poly1305.ARM64MacTraceModel
import Proofs.Poly1305.ARM64MacFragments

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  saveCode restoreCode save_code_events restore_code_events enteredState restoreState)

def macEnterEvents (s : Arm64.State) : List InstructionObservation :=
  frameEnterEvents s.pc s.sp 96#64 ++
    [⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, s.sp - 192#64, []⟩]

def macHeaderEvents (s : Arm64.State) : List InstructionObservation :=
  [nextEvent s.pc s.sp,
   nextEvent (s.pc + 4#64) s.sp [⟨false, s.readReg64 .x1 + 8#64, 8⟩],
   nextEvent (s.pc + 8#64) s.sp,
   nextEvent (s.pc + 12#64) s.sp [⟨false, s.readReg64 .x1 + 16#64, 8⟩],
   nextEvent (s.pc + 16#64) s.sp, nextEvent (s.pc + 20#64) s.sp, nextEvent (s.pc + 24#64) s.sp]

theorem mac_enter_events (s : Arm64.State)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents (callerEnter 96) s = macEnterEvents s := by
  rw [callerEnter, decodedEvents_append, save_code_events _ _ aligned frameAligned writes,
    Crypto.HMACSHA256.ARM64.enter_code _ _ aligned frameAligned writes, macEnterEvents]
  simp [decodedEvents, enteredState, instructionObservation, dataAccesses, subImm, Arm64.execInstWithSvc,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.setMem, BitVec.add_assoc]
  change (Arm64.AddWithCarry64 (s.sp - 96#64) (~~~96#64) true).1 = _
  rw [addWithCarry64_sub, BitVec.sub_sub]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
theorem mac_header_events (s : Arm64.State)
    (offset : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true)
    (count : s.mem.canRead (s.readReg64 .x1 + 16#64) 8 = true) :
    decodedEvents macHeader s = macHeaderEvents s := by
  simp (config := {decide := true}) [macHeader, macHeaderEvents, nextEvent, decodedEvents,
    instructionObservation, dataAccesses, macMove, macAdd, readWord, addImm, Arm64.execInstWithSvc,
    Arm64.evalLogical, Arm64.execLdr, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Memory.readSized, Arm64.shiftVal, Arm64.shift64, addWithCarry64_add,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x9, Arm64.Reg.x19, Arm64.Reg.x20,
    Arm64.Reg.x21, Arm64.Reg.x22, offset, count, BitVec.add_assoc]

theorem mac_full_args_events (s : Arm64.State)
    (low : s.mem.canWrite (macControl s.sp) 8 = true)
    (high : s.mem.canWrite (macControl s.sp + 8#64) 8 = true) :
    decodedEvents macFullArgs s = fullPreparationEvents s.pc s.sp := by
  simp only [macControl, BitVec.add_assoc, show (80#64 + 8#64 : Word) = 88#64 by decide] at low high
  simp (config := {decide := true}) [macFullArgs, macControlArgs, fullPreparationEvents, emptyEvents, nextEvent,
    decodedEvents, instructionObservation, dataAccesses, addImm, macMove, macMaskFull, setReg, Arm64.execInstWithSvc,
    Arm64.evalLogical, Arm64.execLogicalImm, Arm64.execAddSubImm, Arm64.execMoveWide, Arm64.execStp,
    Arm64.evalAddrMode, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x9, addWithCarry64_add,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.Memory.writeSized,
    BitVec.add_assoc, List.range_succ, BitVec.ofNat_add, BitVec.add_zero, low, high]

theorem mac_emit_args_events (s : Arm64.State) : decodedEvents macEmitArgs s = emptyEvents s.pc s.sp 2 := by
  simp (config := {decide := true}) [macEmitArgs, emptyEvents, nextEvent, decodedEvents, instructionObservation,
    dataAccesses, addImm, macMove, Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1, addWithCarry64_add,
    BitVec.add_assoc, List.range_succ, BitVec.ofNat_add, BitVec.add_zero]

theorem mac_tail_guard_events (s : Arm64.State) :
    decodedEvents macTailGuard s =
      [nextEvent s.pc s.sp, ⟨s.pc + 4#64, (runDecoded macTailGuard s).pc, s.sp, s.sp, []⟩] := by
  simp (config := {decide := true}) [macTailGuard, nextEvent, decodedEvents, instructionObservation, dataAccesses,
    runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalImm, Arm64.evalLogical,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x9]
  split <;> rfl

theorem guard_model (a : MacTraceInput) (s : Arm64.State)
    (pc : s.pc = a.entry + 96#64) (sp : s.sp = a.localSP)
    (next : (runDecoded macTailGuard s).pc =
      s.pc + (if a.tailLength = 0 then 84#64 else 8#64)) :
    decodedEvents macTailGuard s = guardEvents a := by
  rw [mac_tail_guard_events, next, pc, sp, guardEvents]
  by_cases empty : a.tailLength = 0
  · simp only [if_pos empty, BitVec.add_assoc]
    rfl
  · simp only [if_neg empty, BitVec.add_assoc]
    rfl

end Crypto.Poly1305.ARM64
