import Proofs.BlsFp2Sqrt.ARMBinaryPublic
import Proofs.BlsFp2Sqrt.ARMStart
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (callerEnter reserveLocals reserve_locals subImm
  fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append enteredState
  enter_code saveCode save_code_events frameEnterEvents)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def captureEvents (pc sp : Address) : List InstructionObservation :=
  frameEnterEvents pc sp 96#64 ++
    [⟨pc + 28#64, pc + 32#64, sp - 96#64, sp - 288#64, []⟩,
     ⟨pc + 32#64, pc + 36#64, sp - 288#64, sp - 288#64, []⟩,
     ⟨pc + 36#64, pc + 40#64, sp - 288#64, sp - 288#64, []⟩,
     ⟨pc + 40#64, pc + 44#64, sp - 288#64, sp - 288#64, []⟩]

private theorem setup_events (s : State) :
    decodedEvents setup s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 8#64, s.pc + 12#64, s.sp, s.sp, []⟩] := by
  simp (config := {decide := true}) [decodedEvents, instructionObservation, dataAccesses, setup,
    move, execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.advancePC, State.setPC, BitVec.add_assoc]

private theorem reserve_event (s : State) :
    instructionObservation (subImm .sp .sp 192) s =
      ⟨s.pc, s.pc + 4#64, s.sp, s.sp - 192#64, []⟩ := by
  have shape := reserve_locals s 192
  unfold instructionObservation
  change (⟨s.pc, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 192) s).pc, s.sp,
     (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 192) s).sp, _⟩ : InstructionObservation) = _
  rw [shape]
  rfl

theorem capture_public {base : Address} (c : Invocation base) :
    decodedEvents enter c.cpu = captureEvents base c.cpu.sp := by
  have saved := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64 (eq_of_beq c.alignedSP) (by decide)
  have ready := saved_write c
  unfold enter callerEnter
  rw [List.append_assoc, decodedEvents_append, save_code_events _ _ c.alignedSP saved ready,
    enter_code _ _ c.alignedSP saved ready]
  change _ ++ (instructionObservation (subImm .sp .sp 192) (enteredState c.cpu 96#64) ::
    decodedEvents setup (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 192) (enteredState c.cpu 96#64))) = _
  rw [reserve_event, reserve_locals, setup_events]
  dsimp only [captureEvents, reserveLocals, enteredState, State.setPC, State.advancePC]
  rw [c.pc]
  simp only [State.writeReg64, State.setMem, BitVec.sub_sub, BitVec.add_assoc]
  rfl

theorem start_pair {base : Address} (c d : Invocation base) (same : SameLayout c.cpu d.cpu) :
    ∃ events, events.length = 11 ∧ LinkedExecution (imageAt base) c.cpu events (captured c.cpu) ∧
      LinkedExecution (imageAt base) d.cpu events (captured d.cpu) ∧
      Cursor base c.cpu (captured c.cpu) 44 ∧ Cursor base d.cpu (captured d.cpu) 44 := by
  obtain ⟨_, _, left, ctxS⟩ := start c
  obtain ⟨_, _, right, ctxT⟩ := start d
  have activeS : (captured c.cpu).status = .Running := left.live.trans c.active
  have activeT : (captured d.cpu).status = .Running := right.live.trans d.active
  have pcS : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have pcT : d.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using d.pc
  obtain ⟨s, walkS⟩ := fragment_replay prologue_check pcS (c.loaded .wrapper) activeS
  obtain ⟨t, walkT⟩ := fragment_replay prologue_check pcT (d.loaded .wrapper) activeT
  have first : LinkedExecution (imageAt base) c.cpu s (captured c.cpu) :=
    replay_linked (routine := Image.wrapper) walkS (checkStraightLine_permitted prologue_check)
  have second : LinkedExecution (imageAt base) d.cpu t (captured d.cpu) :=
    replay_linked (routine := Image.wrapper) walkT (checkStraightLine_permitted prologue_check)
  have agrees : s = t := by
    rw [walkS.decoded_events, walkT.decoded_events, capture_public c, capture_public d, same.stack]
  have count : s.length = 11 := by
    rw [walkS.decoded_events, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    decide +kernel
  exact ⟨s, count, first, agrees.symm ▸ second, ⟨Captured.pointers left, ctxS, left.pc, activeS⟩,
    ⟨Captured.pointers right, ctxT, right.pc, activeT⟩⟩

end Crypto.BlsFp2Sqrt.ARM64
