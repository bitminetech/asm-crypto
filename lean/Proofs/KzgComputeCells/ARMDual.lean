import Proofs.KzgBlobToPoly.ARMEqual
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 28000
namespace Crypto.Kzg.BlobToPoly.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrFromBytes (parse)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open private complete_status from Proofs.KzgBlobToPoly.ARMLoop
open private incomplete_status from Proofs.KzgBlobToPoly.ARMLoop
open private success_platform from Proofs.KzgBlobToPoly.ARMLoop
open private branch_platform from Proofs.KzgBlobToPoly.ARMLoop
open private resume_platform from Proofs.KzgBlobToPoly.ARMLoop
open private Iteration.accept_status from Proofs.KzgBlobToPoly.ARMLoopTrace
open private Iteration.reject_status from Proofs.KzgBlobToPoly.ARMLoopTrace

/-- Matched traces, keeping the result and budget of both decoders for the continuation. -/
theorem decoder_pair {base : Word} {c d : Invocation base} (same : SamePublic c d)
    {s t : State} {i : Nat} (left : Cursor c s i) (right : Cursor d t i)
    (progressA : Progress c s i) (progressB : Progress d t i) (validSoFar : i ≤ (outputs c).length) :
    ∃ a b events, LoopResult c s a i events ∧ LoopResult d t b i events := by
  have equalLength := congrArg List.length same.outputs
  induction fuel : (outputs c).length - i generalizing s t i with
  | zero =>
    have stopped : i = (outputs c).length := by omega
    have stoppedB := stopped.trans equalLength
    by_cases complete : i = c.n
    · have leftLast : Cursor c s c.n := complete ▸ left
      have rightLast : Cursor d t d.n := (complete.trans same.count) ▸ right
      obtain ⟨a, bound, aPath, aExit, aStatus, aMem, aTrace⟩ := exit_on_success leftLast progressA.resources
      obtain ⟨b, _, bPath, bExit, bStatus, bMem, bTrace⟩ := exit_on_success rightLast progressB.resources
      have eq := aTrace.trans ((success_matched same left right complete).trans bTrace.symm)
      rw [← eq] at bPath
      have count := same.count
      have finished := stopped.symm.trans complete
      have finishedB := stoppedB.symm.trans (complete.trans count)
      refine ⟨_,_,a,⟨aPath,aExit,?_,aStatus.trans (complete_status c finished).symm,
        stopped ▸ progressA.with_memory aMem,success_platform _⟩,
        ⟨bPath,bExit,?_,bStatus.trans (complete_status d finishedB).symm,
          stoppedB ▸ progressB.with_memory bMem,success_platform _⟩⟩ <;> omega
    · have hi : i < c.n := by have := outputs_bounded c; omega
      have hiB : i < d.n := same.count ▸ hi
      obtain ⟨a, aEvents, aStep⟩ := iteration left hi progressA.resources
      obtain ⟨b, bEvents, bStep⟩ := iteration right hiB progressB.resources
      have eq := Iteration.matched same left right hi progressA.keptInput progressB.keptInput
        progressA.resources progressB.resources aStep bStep
      have aProgress := progressA.reject aStep stopped hi
      have bProgress := progressB.reject bStep stoppedB hiB
      have aCode := Iteration.reject_status progressA aStep stopped hi
      have bCode := Iteration.reject_status progressB bStep stoppedB hiB
      obtain ⟨aTail, tailLen, aPath, aExit, aStatus, aMem, aTrace⟩ :=
        exit_on_reject left aStep (aProgress.resources.loaded .wrapper) aCode
      obtain ⟨bTail, _, bPath, bExit, bStatus, bMem, bTrace⟩ :=
        exit_on_reject right bStep (bProgress.resources.loaded .wrapper) bCode
      have stack := (aStep.stack.trans left.stack).trans
        ((congrArg (· - 96#64) same.stack).trans (bStep.stack.trans right.stack).symm)
      have tailEq := aTrace.trans ((failure_matched (aStep.returned.trans bStep.returned.symm)
        stack aCode bCode).trans bTrace.symm)
      have bCombined := bStep.path.append bPath
      rw [← eq, ← tailEq] at bCombined
      have count := same.count
      have cap := aStep.bounded
      refine ⟨_,_,aEvents ++ aTail,
        ⟨aStep.path.append aPath,aExit,?_,aStatus.trans (incomplete_status c (by omega)).symm,
          stopped ▸ aProgress.with_memory aMem,aStep.platform.trans (branch_platform _)⟩,
        ⟨bCombined,bExit,?_,bStatus.trans (incomplete_status d (by omega)).symm,
          stoppedB ▸ bProgress.with_memory bMem,bStep.platform.trans (branch_platform _)⟩⟩
      all_goals rw [List.length_append];omega
  | succ rest ih =>
    have inside : i < (outputs c).length := by omega
    have insideB : i < (outputs d).length := equalLength ▸ inside
    have hi := Nat.lt_of_lt_of_le inside (outputs_bounded c)
    have hiB := Nat.lt_of_lt_of_le insideB (outputs_bounded d)
    obtain ⟨a, aEvents, aStep⟩ := iteration left hi progressA.resources
    obtain ⟨b, bEvents, bStep⟩ := iteration right hiB progressB.resources
    have eq := Iteration.matched same left right hi progressA.keptInput progressB.keptInput
      progressA.resources progressB.resources aStep bStep
    have aProgress := progressA.accept aStep inside
    have bProgress := progressB.accept bStep insideB
    have aCode := Iteration.accept_status progressA aStep inside
    have bCode := Iteration.accept_status progressB bStep insideB
    obtain ⟨aTail, tailLen, aPath, aNext, aMem, aTrace⟩ :=
      resume left aStep (aProgress.resources.loaded .wrapper) aCode
    obtain ⟨bTail, _, bPath, bNext, bMem, bTrace⟩ :=
      resume right bStep (bProgress.resources.loaded .wrapper) bCode
    have stack := (aStep.stack.trans left.stack).trans
      ((congrArg (· - 96#64) same.stack).trans (bStep.stack.trans right.stack).symm)
    have tailEq := aTrace.trans ((resume_matched (aStep.returned.trans bStep.returned.symm)
      stack aCode bCode).trans bTrace.symm)
    obtain ⟨outA, outB, events, leftRun, rightRun⟩ := ih aNext bNext (aProgress.with_memory aMem)
      (bProgress.with_memory bMem) (by omega) (by omega)
    have bCombined := (bStep.path.append bPath).append rightRun.path
    rw [← eq, ← tailEq] at bCombined
    have count := same.count
    have cap := aStep.bounded
    have future := leftRun.budget
    refine ⟨outA,outB,aEvents ++ aTail ++ events,
      ⟨(aStep.path.append aPath).append leftRun.path,leftRun.exit,?_,leftRun.status,leftRun.output,(aStep.platform.trans (resume_platform _)).trans leftRun.platform⟩,
      ⟨bCombined,rightRun.exit,?_,rightRun.status,rightRun.output,(bStep.platform.trans (resume_platform _)).trans rightRun.platform⟩⟩
    all_goals rw [List.length_append,List.length_append];omega

#print axioms decoder_pair
end Crypto.Kzg.BlobToPoly.ARM64
