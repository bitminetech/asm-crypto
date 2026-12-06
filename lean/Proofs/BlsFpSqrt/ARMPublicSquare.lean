import Proofs.BlsFpSqrt.ARMPublicCore

namespace Crypto.BlsFpSqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (call_observation_public)

private theorem square_args_state (s : State) :
    (runDecoded squareArguments s).pc = s.pc + 12#64 ∧ (runDecoded squareArguments s).sp = s.sp := by
  rw [square_shape]
  simp [squareSetup, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
    State.advancePC, State.writeReg, State.writeReg64, BitVec.add_assoc]

theorem squares_paired {base : Address} {c d : Invocation base} {s t : State}
    {initial : List InstructionObservation} (same : SamePublic c d)
    (left : Powered c s) (right : Powered d t)
    (walkS : LinkedExecution (imageAt base) c.cpu initial s)
    (walkT : LinkedExecution (imageAt base) d.cpu initial t) :
    ∃ outS outT trace, trace.length = 455 ∧
      LinkedExecution (imageAt base) s trace outS ∧ LinkedExecution (imageAt base) t trace outT ∧
      Squared c s outS ∧ Squared d t outT := by
  obtain ⟨outS, a, forwardS, resultS, seenS⟩ := square_detailed c left walkS
  obtain ⟨outT, b, forwardT, resultT, seenT⟩ := square_detailed d right walkT
  obtain ⟨setupS, childS, stagedS, multiplyS, boundS⟩ := seenS.observed
  obtain ⟨setupT, childT, stagedT, multiplyT, boundT⟩ := seenT.observed
  have stack : s.sp = t.sp := left.stack.trans ((congrArg (· - 192#64) same.stack).trans right.stack.symm)
  have pc := left.pc.trans right.pc.symm
  have staged := square_args_public stagedS stagedT pc stack
  have child := square_child_public same left right multiplyS multiplyT
  have atCall : (runDecoded squareArguments s).pc = (runDecoded squareArguments t).pc := by
    rw [(square_args_state s).1, (square_args_state t).1, pc]
  have callSP : (runDecoded squareArguments s).sp = (runDecoded squareArguments t).sp := by
    rw [(square_args_state s).2, (square_args_state t).2, stack]
  have called := call_observation_public (BitVec.ofInt 64 (arm64MulDelta - 64)) atCall callSP
  change instructionObservation squareCall (runDecoded squareArguments s) =
    instructionObservation squareCall (runDecoded squareArguments t) at called
  have traceSame : a = b := by rw [boundS, boundT, staged, child, called]
  refine ⟨outS, outT, a, ?_, forwardS, traceSame.symm ▸ forwardT, resultS, resultT⟩
  rw [boundS, List.length_append, List.length_append, stagedS.event_count, path_sizes.2.1,
    multiplyS.event_count, Crypto.BlsFpMul.ARM64.stepCount]
  rfl

end Crypto.BlsFpSqrt.ARM64
