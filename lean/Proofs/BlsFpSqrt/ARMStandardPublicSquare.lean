import Proofs.BlsFpSqrt.ARMStandardPublicCore

namespace Crypto.BlsFpSqrt.ARM64.Standard

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (call_observation_public)

private theorem square_child_public {base : Address} {c d : Invocation base} {s t outS outT : State}
    {a b : List InstructionObservation} (same : SamePublic c d)
    (left : Powered c s) (right : Powered d t)
    (walkS : Crypto.Poly1305.ARM64.Replay (imageAt base .multiply) (narrowedSquare base s) Crypto.BlsFpMul.ARM64.stagedCode a outS)
    (walkT : Crypto.Poly1305.ARM64.Replay (imageAt base .multiply) (narrowedSquare base t) Crypto.BlsFpMul.ARM64.stagedCode b outT) : a = b := by
  have entryS := square_entry s left.pc
  have entryT := square_entry t right.pc
  have sp : s.sp = t.sp := by rw [left.stack, right.stack, candidateAt, candidateAt, same.stack]
  have stack : (squareEntry s).sp = (squareEntry t).sp := by rw [entryS.stack, entryT.stack, sp]
  have pub : Crypto.AES128CTR.ARM64.PublicRegisters (Crypto.BlsFpMul.ARM64.StandardTrace.publicArgs .entry)
      (narrowedSquare base s) (narrowedSquare base t) := by
    refine ⟨?_, ?_, ?_⟩
    · exact (view_pc _ _).trans (entryS.pc.trans (entryT.pc.symm.trans (view_pc _ _).symm))
    · exact (view_sp _ _).trans (stack.trans (view_sp _ _).symm)
    · intro r known
      simp only [Crypto.BlsFpMul.ARM64.StandardTrace.publicArgs, List.mem_cons, List.not_mem_nil, or_false] at known
      rcases known with rfl | rfl | rfl | rfl
      all_goals simp only [narrowedSquare, view_reg]
      · change (squareEntry s).readReg64 .x0 = (squareEntry t).readReg64 .x0
        rw [entryS.left, entryT.left, sp]
      · change (squareEntry s).readReg64 .x1 = (squareEntry t).readReg64 .x1
        rw [entryS.right, entryT.right, sp]
      · change (squareEntry s).readReg64 .x2 = (squareEntry t).readReg64 .x2
        rw [entryS.output, entryT.output, sp]
      · change (squareEntry s).readReg64 .lr = (squareEntry t).readReg64 .lr
        rw [entryS.link, entryT.link]
  exact Crypto.BlsFpMul.ARM64.StandardPublic.public_trace walkS walkT pub

private theorem square_args_state (s : State) :
    (runDecoded squareSetup s).pc = s.pc + 12#64 ∧ (runDecoded squareSetup s).sp = s.sp := by
  simp [squareSetup, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
    State.advancePC, State.writeReg, State.writeReg64, BitVec.add_assoc]

theorem squares_paired {base : Address} {c d : Invocation base} {s t : State}
    {initial : List InstructionObservation} (same : SamePublic c d)
    (left : Powered c s) (right : Powered d t)
    (walkS : LinkedExecution (imageAt base) c.cpu initial s)
    (walkT : LinkedExecution (imageAt base) d.cpu initial t) :
    ∃ outS outT trace, trace.length = 460 ∧
      LinkedExecution (imageAt base) s trace outS ∧ LinkedExecution (imageAt base) t trace outT ∧
      Squared c s outS ∧ Squared d t outT := by
  obtain ⟨outS, a, forwardS, resultS, seenS⟩ := square_detailed c left walkS
  obtain ⟨outT, b, forwardT, resultT, seenT⟩ := square_detailed d right walkT
  obtain ⟨setupS, childS, childOutS, stagedS, multiplyS, boundS⟩ := seenS.observed
  obtain ⟨setupT, childT, childOutT, stagedT, multiplyT, boundT⟩ := seenT.observed
  have stack : s.sp = t.sp := left.stack.trans ((congrArg (· - 192#64) same.stack).trans right.stack.symm)
  have pc := left.pc.trans right.pc.symm
  have staged := square_args_public stagedS stagedT pc stack
  have child := square_child_public same left right multiplyS multiplyT
  have atCall : (runDecoded squareSetup s).pc = (runDecoded squareSetup t).pc := by
    rw [(square_args_state s).1, (square_args_state t).1, pc]
  have callSP : (runDecoded squareSetup s).sp = (runDecoded squareSetup t).sp := by
    rw [(square_args_state s).2, (square_args_state t).2, stack]
  have called := call_observation_public (BitVec.ofInt 64 (Crypto.BlsFpSqrt.Standard.arm64MulDelta - 68)) atCall callSP
  change instructionObservation squareCall (runDecoded squareSetup s) =
    instructionObservation squareCall (runDecoded squareSetup t) at called
  have traceSame : a = b := by rw [boundS, boundT, staged, child, called]
  refine ⟨outS, outT, a, ?_, forwardS, traceSame.symm ▸ forwardT, resultS, resultT⟩
  rw [boundS, List.length_append, List.length_append, stagedS.event_count, multiplyS.event_count, Crypto.BlsFpMul.ARM64.StandardCall.stepCount]
  rfl

end Crypto.BlsFpSqrt.ARM64.Standard
