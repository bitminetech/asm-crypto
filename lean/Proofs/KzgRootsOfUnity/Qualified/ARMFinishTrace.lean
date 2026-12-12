import Proofs.KzgRootsOfUnity.Qualified.ARMSerial

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (instructionObservation InstructionObservation runDecoded
  addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restoreCode restore_code_events)
open Crypto.Kzg.FrPow.ARM64 (Restoration)
open Crypto.X25519.Mul.ARM64 (movz)

private def finishHead : List Instr :=
  [movz .x0 0, .addSubImm .W64 .ADD .sp .sp 80 false]

private theorem head_events (s : State) : decodedEvents finishHead s =
    [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
     ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp + 80#64, []⟩] := by
  simp (config := {decide := true}) [finishHead, decodedEvents, instructionObservation,
    Crypto.ARM64.Imported.dataAccesses, movz, Arm64.execInstWithSvc, Arm64.execMoveWide,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
    State.advancePC, State.setPC, State.readReg64, State.writeReg64, BitVec.add_assoc]

theorem finish_events {s t first second : State} (left : Restoration first (returnedFromLocals s))
    (right : Restoration second (returnedFromLocals t)) (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (link : first.readReg64 .lr = second.readReg64 .lr) :
    decodedEvents finishCode s = decodedEvents finishCode t := by
  have pcAfter : (returnedFromLocals s).pc = (returnedFromLocals t).pc := congrArg (· + 8#64) pc
  have spAfter : (returnedFromLocals s).sp = (returnedFromLocals t).sp := congrArg (· + 80#64) stack
  have firstLink : (returnedFromLocals s).mem.read64 ((returnedFromLocals s).sp + 8#64) = first.readReg64 .lr := left.preserved 1
  have secondLink : (returnedFromLocals t).mem.read64 ((returnedFromLocals t).sp + 8#64) = second.readReg64 .lr := right.preserved 1
  change decodedEvents (finishHead ++ restoreCode 96#64) s =
    decodedEvents (finishHead ++ restoreCode 96#64) t
  rw [decodedEvents_append, decodedEvents_append, head_events, head_events]
  change _ ++ decodedEvents (restoreCode 96#64) (runDecoded _ s) =
    _ ++ decodedEvents (restoreCode 96#64) (runDecoded _ t)
  rw [finishHead, finish_head, finish_head, restore_code_events _ _ left.aligned left.readable,
    restore_code_events _ _ right.aligned right.readable,
    firstLink, secondLink, pc, stack, pcAfter, spAfter, link]

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
