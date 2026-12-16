import Proofs.KzgBlobToPoly.RISCVEqual
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 28000
namespace Crypto.Kzg.BlobToPoly.RISCV64
open Crypto.RISCV64 (CPU Addr Access Reg reg_put reg_advance)
open Crypto.Poly1305.RISCV64 (Op observations)
open Crypto.Kzg.FrFromBytes (parse)
open Crypto.Kzg.FrFromDigest (digestAt)
open private complete_status from Proofs.KzgBlobToPoly.RISCVLoop
open private incomplete_status from Proofs.KzgBlobToPoly.RISCVLoop
open private success_fixed from Proofs.KzgBlobToPoly.RISCVLoop
open private resume_fixed from Proofs.KzgBlobToPoly.RISCVLoop
open private checked_fixed from Proofs.KzgBlobToPoly.RISCVLoop
open private event_length from Proofs.KzgBlobToPoly.RISCVLoop
open private Iteration.accept_status from Proofs.KzgBlobToPoly.RISCVLoopTrace
open private Iteration.reject_status from Proofs.KzgBlobToPoly.RISCVLoopTrace

/-- Matched traces, keeping the result and budget of both decoders for the continuation. -/
theorem decoder_pair {base : Addr} {c d : Invocation base} (same : SamePublic c d)
    {s t : CPU} {i : Nat} (left : Cursor c s i) (right : Cursor d t i)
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
      obtain ⟨aPath, aExit, aStatus, aMem⟩ := exit_on_success leftLast progressA.resources
      obtain ⟨bPath, bExit, bStatus, bMem⟩ := exit_on_success rightLast progressB.resources
      have eq := success_matched same left right complete
      rw [← eq] at bPath
      have count := same.count
      have finished := stopped.symm.trans complete
      have finishedB := stoppedB.symm.trans (complete.trans count)
      have bound : (successfulTailTrace s).length ≤ 3 := by
        simp only [successfulTailTrace, List.length_append, event_length]
        decide +kernel
      refine ⟨_,_,successfulTailTrace s,⟨aPath,aExit,?_,aStatus.trans (complete_status c finished).symm,
        stopped ▸ progressA.with_memory aMem,success_fixed _⟩,
        ⟨bPath,bExit,?_,bStatus.trans (complete_status d finishedB).symm,
          stoppedB ▸ progressB.with_memory bMem,success_fixed _⟩⟩ <;> omega
    · have hi : i < c.n := by have := outputs_bounded c; omega
      have hiB : i < d.n := same.count ▸ hi
      obtain ⟨a, aEvents, aStep⟩ := iteration left hi progressA.resources
      obtain ⟨b, bEvents, bStep⟩ := iteration right hiB progressB.resources
      have eq := Iteration.matched same left right hi progressA progressB aStep bStep
      have aProgress := progressA.reject aStep stopped hi
      have bProgress := progressB.reject bStep stoppedB hiB
      have aCode := Iteration.reject_status progressA aStep stopped hi
      have bCode := Iteration.reject_status progressB bStep stoppedB hiB
      obtain ⟨aPath, aExit, aStatus, aMem⟩ := exit_on_reject left aStep aProgress.resources aCode
      obtain ⟨bPath, bExit, bStatus, bMem⟩ := exit_on_reject right bStep bProgress.resources bCode
      have tailEq := failure_matched (aStep.returned.trans bStep.returned.symm)
      have bCombined := bStep.path.append bPath
      rw [← eq, ← tailEq] at bCombined
      have count := same.count
      have cap := aStep.bounded
      have small : Crypto.Kzg.FrFromBytes.RISCV64.stepBound ≤ 2000 := by decide +kernel
      have tailLen : (failingTailTrace a).length ≤ 2 := by
        simp only [failingTailTrace,event_length]
        decide +kernel
      refine ⟨_,_,aEvents ++ failingTailTrace a,
        ⟨aStep.path.append aPath,aExit,?_,aStatus.trans (incomplete_status c (by omega)).symm,
          stopped ▸ aProgress.with_memory aMem,fun r hit => (checked_fixed _ r).trans (aStep.fixed r hit)⟩,
        ⟨bCombined,bExit,?_,bStatus.trans (incomplete_status d (by omega)).symm,
          stoppedB ▸ bProgress.with_memory bMem,fun r hit => (checked_fixed _ r).trans (bStep.fixed r hit)⟩⟩
      all_goals rw [List.length_append];omega
  | succ rest ih =>
    have inside : i < (outputs c).length := by omega
    have insideB : i < (outputs d).length := equalLength ▸ inside
    have hi := Nat.lt_of_lt_of_le inside (outputs_bounded c)
    have hiB := Nat.lt_of_lt_of_le insideB (outputs_bounded d)
    obtain ⟨a, aEvents, aStep⟩ := iteration left hi progressA.resources
    obtain ⟨b, bEvents, bStep⟩ := iteration right hiB progressB.resources
    have eq := Iteration.matched same left right hi progressA progressB aStep bStep
    have aProgress := progressA.accept aStep inside
    have bProgress := progressB.accept bStep insideB
    have aCode := Iteration.accept_status progressA aStep inside
    have bCode := Iteration.accept_status progressB bStep insideB
    obtain ⟨aPath, aNext, aMem⟩ := resume left aStep aProgress.resources aCode
    obtain ⟨bPath, bNext, bMem⟩ := resume right bStep bProgress.resources bCode
    have tailEq := resume_matched (aStep.returned.trans bStep.returned.symm) aCode bCode
    obtain ⟨outA, outB, events, leftRun, rightRun⟩ := ih aNext bNext (aProgress.with_memory aMem)
      (bProgress.with_memory bMem) (by omega) (by omega)
    have bCombined := (bStep.path.append bPath).append rightRun.path
    rw [← eq, ← tailEq] at bCombined
    have count := same.count
    have cap := aStep.bounded
    have small : Crypto.Kzg.FrFromBytes.RISCV64.stepBound ≤ 2000 := by decide +kernel
    have tailLen : (resumeTrace a).length ≤ 4 := by
      simp only [resumeTrace,failingTailTrace,List.length_append,event_length]
      decide +kernel
    have future := leftRun.budget
    refine ⟨outA,outB,aEvents ++ resumeTrace a ++ events,
      ⟨(aStep.path.append aPath).append leftRun.path,leftRun.exit,?_,leftRun.status,leftRun.output,fun r hit => (leftRun.fixed r hit).trans ((resume_fixed _ r hit).trans (aStep.fixed r hit))⟩,
      ⟨bCombined,rightRun.exit,?_,rightRun.status,rightRun.output,fun r hit => (rightRun.fixed r hit).trans ((resume_fixed _ r hit).trans (bStep.fixed r hit))⟩⟩
    all_goals rw [List.length_append,List.length_append];omega

#print axioms decoder_pair
end Crypto.Kzg.BlobToPoly.RISCV64
