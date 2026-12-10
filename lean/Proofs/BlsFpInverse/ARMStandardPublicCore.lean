import Proofs.BlsFpInverse.ARMStandardReturn
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.BlsFpPow.ARMStandardWholePublic
import Proofs.BlsFpMul.ARMReplay
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFpInverse.ARM64.Standard

open Crypto.BlsFpInverse.Standard

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment needsFlags call_observation_public)
open Crypto.Poly1305.ARM64 (Replay)

structure SamePublic {base : Address} (c d : Invocation base) : Prop where
  stack : c.cpu.sp = d.cpu.sp
  input : (inputArea c.cpu).base = (inputArea d.cpu).base
  output : (outputArea c.cpu).base = (outputArea d.cpu).base
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr

open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events frameEnterEvents enter_code enteredState)

private def setupEvents (pc sp : Address) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩,
   ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩]

private theorem setup_events (s : State) :
    decodedEvents setup s = setupEvents s.pc s.sp := by
  simp (config := {decide := true}) [decodedEvents, instructionObservation, dataAccesses, setup, setupEvents,
    execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.advancePC, State.setPC, BitVec.add_assoc]

private theorem entry_events {base : Address} (c : Invocation base) :
    decodedEvents enter c.cpu = frameEnterEvents base c.cpu.sp 96#64 ++ setupEvents (base + 28#64) (c.cpu.sp - 96#64) := by
  have g := entry_grants c
  rw [entry_shape, decodedEvents_append, save_code_events _ _ g.aligned g.savedAligned g.saved,
    enter_code _ _ g.aligned g.savedAligned g.saved, setup_events]
  change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++ setupEvents (c.cpu.pc + 28#64) (c.cpu.sp - 96#64) = _
  rw [c.pc]

theorem entry_public {base : Address} {c d : Invocation base} {outS outT : State}
    {a b : List InstructionObservation}
    (left : Replay (imageAt base .inverse) c.cpu enter a outS)
    (right : Replay (imageAt base .inverse) d.cpu enter b outT) (same : SamePublic c d) : a = b := by
  rw [left.decoded_events, right.decoded_events, entry_events c, entry_events d, same.stack]

end Crypto.BlsFpInverse.ARM64.Standard
