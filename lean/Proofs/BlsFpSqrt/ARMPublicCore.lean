import Proofs.BlsFpSqrt.ARMBody
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.BlsFpPow.ARMWholePublic
import Proofs.BlsFpMul.ARMReplay
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFpSqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment needsFlags call_observation_public)
open Crypto.Poly1305.ARM64 (Replay)

structure SamePublic {base : Address} (c d : Invocation base) : Prop where
  stack : c.cpu.sp = d.cpu.sp
  input : (inputArea c.cpu).base = (inputArea d.cpu).base
  output : (outputArea c.cpu).base = (outputArea d.cpu).base
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr
  status : accepted c.cpu = accepted d.cpu

open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events frameEnterEvents enter_code enteredState)

private def setupEvents (pc sp : Address) : List InstructionObservation :=
  let localSP := sp - 96#64
  [⟨pc, pc + 4#64, sp, localSP, []⟩,
   ⟨pc + 4#64, pc + 8#64, localSP, localSP, []⟩,
   ⟨pc + 8#64, pc + 12#64, localSP, localSP, []⟩,
   ⟨pc + 12#64, pc + 16#64, localSP, localSP, []⟩,
   ⟨pc + 16#64, pc + 20#64, localSP, localSP, []⟩]

private theorem setup_events (s : State) :
    decodedEvents setup s = setupEvents s.pc s.sp := by
  simp (config := {decide := true}) [decodedEvents, instructionObservation, dataAccesses, setup, setupEvents,
    execInstWithSvc, execAddSubImm, execLogicalShift, evalLogical, evalAddSub, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.advancePC, State.setPC, BitVec.add_assoc]
  rw [show 18446744073709551519#64 = ~~~96#64 from rfl, addWithCarry64_sub]

private theorem entry_events {base : Address} (c : Invocation base) :
    decodedEvents enter c.cpu = frameEnterEvents base c.cpu.sp 96#64 ++ setupEvents (base + 28#64) (c.cpu.sp - 96#64) := by
  have g := entry_grants c
  rw [entry_shape, decodedEvents_append, save_code_events _ _ g.aligned g.savedAligned g.saved,
    enter_code _ _ g.aligned g.savedAligned g.saved, setup_events]
  change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++ setupEvents (c.cpu.pc + 28#64) (c.cpu.sp - 96#64) = _
  rw [c.pc]

theorem entry_public {base : Address} {c d : Invocation base} {outS outT : State}
    {a b : List InstructionObservation}
    (left : Replay (imageAt base .sqrt) c.cpu enter a outS)
    (right : Replay (imageAt base .sqrt) d.cpu enter b outT) (same : SamePublic c d) : a = b := by
  rw [left.decoded_events, right.decoded_events, entry_events c, entry_events d, same.stack]

theorem square_args_public {base : Address} {s t outS outT : State} {a b : List InstructionObservation}
    (left : Replay (imageAt base .sqrt) s squareArguments a outS)
    (right : Replay (imageAt base .sqrt) t squareArguments b outT)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) : a = b := by
  have known : PublicRegisters [] s t := ⟨pc, sp, fun _ member => (List.not_mem_nil member).elim⟩
  exact (replay_public left right known (by
    intro impossible
    have noFlags : needsFlags squareArguments = false := by decide +kernel
    rw [noFlags] at impossible
    cases impossible) (by decide +kernel)).1

theorem square_child_public {base : Address} {c d : Invocation base} {s t outS outT : State}
    {a b : List InstructionObservation} (same : SamePublic c d)
    (left : Powered c s) (right : Powered d t)
    (walkS : Replay (imageAt base .multiply) (squareEntry s) Crypto.BlsFpMul.ARM64.code a outS)
    (walkT : Replay (imageAt base .multiply) (squareEntry t) Crypto.BlsFpMul.ARM64.code b outT) :
    a = b := by
  have entryS := square_entry s left.pc
  have entryT := square_entry t right.pc
  have sp : s.sp = t.sp := by rw [left.stack, right.stack, candidateAt, candidateAt, same.stack]
  have stack : (squareEntry s).sp = (squareEntry t).sp := by rw [entryS.stack, entryT.stack, sp]
  have pub : PublicRegisters (Crypto.BlsFpMul.ARM64.publicArgs .entry) (squareEntry s) (squareEntry t) := by
    refine ⟨entryS.pc.trans entryT.pc.symm, stack, ?_⟩
    intro r known
    simp only [Crypto.BlsFpMul.ARM64.publicArgs, List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl | rfl
    · change (squareEntry s).readReg64 .x0 = (squareEntry t).readReg64 .x0
      rw [entryS.output, entryT.output, sp]
    · change (squareEntry s).readReg64 .x1 = (squareEntry t).readReg64 .x1
      rw [entryS.left, entryT.left, sp]
    · change (squareEntry s).readReg64 .x2 = (squareEntry t).readReg64 .x2
      rw [entryS.right, entryT.right, sp]
    · change (squareEntry s).readReg64 .lr = (squareEntry t).readReg64 .lr
      rw [entryS.link, entryT.link]
  exact Crypto.BlsFpMul.ARM64.public_trace walkS walkT pub

end Crypto.BlsFpSqrt.ARM64
