import Proofs.KzgBlobToPoly.X86Equal
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 28000
namespace Crypto.Kzg.BlobToPoly.X86_64
open X86
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.FrFromBytes (parse)
open Crypto.Kzg.FrFromDigest (digestAt)
open private complete_status from Proofs.KzgBlobToPoly.X86Loop
open private incomplete_status from Proofs.KzgBlobToPoly.X86Loop
open private event_length from Proofs.KzgBlobToPoly.X86Loop
open private Iteration.accept_status from Proofs.KzgBlobToPoly.X86LoopTrace
open private Iteration.reject_status from Proofs.KzgBlobToPoly.X86LoopTrace

/-- Matched traces, keeping the result and budget of both decoders for the continuation. -/
theorem decoder_pair {base : Val} {c d : Invocation base} (same : SamePublic c d)
    {s t : Cpu} {i : Nat} (left : Cursor c s i) (right : Cursor d t i)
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
        stopped ▸ progressA.with_memory aMem⟩,
        ⟨bPath,bExit,?_,bStatus.trans (complete_status d finishedB).symm,
          stoppedB ▸ progressB.with_memory bMem⟩⟩ <;> omega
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
      have tailEq := failure_matched (aStep.returned.trans bStep.returned.symm) aStep.live bStep.live
      have bCombined := bStep.path.append bPath
      rw [← eq, ← tailEq] at bCombined
      have count := same.count
      have cap := aStep.bound
      have small : Crypto.Kzg.FrFromBytes.X86_64.stepBound ≤ 500 := by decide +kernel
      have tailLen : (failingTailTrace a).length ≤ 2 := by
        simp only [failingTailTrace,event_length]
        decide +kernel
      refine ⟨_,_,aEvents ++ failingTailTrace a,
        ⟨aStep.path.append aPath,aExit,?_,aStatus.trans (incomplete_status c (by omega)).symm,
          stopped ▸ aProgress.with_memory aMem⟩,
        ⟨bCombined,bExit,?_,bStatus.trans (incomplete_status d (by omega)).symm,
          stoppedB ▸ bProgress.with_memory bMem⟩⟩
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
    have site : a.rip + 16#64 = base + 66#64 := by rw [aStep.returned, BitVec.add_assoc]; rfl
    have canonicalEdge : canonical (a.rip + 16#64) = true :=
      site.symm ▸ canonical_site c .wrapper 66 (by decide +kernel)
    have tailEq := resume_matched (aStep.returned.trans bStep.returned.symm) aStep.live bStep.live canonicalEdge aCode bCode
    obtain ⟨outA, outB, events, leftRun, rightRun⟩ := ih aNext bNext (aProgress.with_memory aMem)
      (bProgress.with_memory bMem) (by omega) (by omega)
    have bCombined := (bStep.path.append bPath).append rightRun.path
    rw [← eq, ← tailEq] at bCombined
    have count := same.count
    have cap := aStep.bound
    have small : Crypto.Kzg.FrFromBytes.X86_64.stepBound ≤ 500 := by decide +kernel
    have tailLen : (resumeTrace a).length ≤ 4 := by
      simp only [resumeTrace,failingTailTrace,List.length_append,event_length]
      decide +kernel
    have future := leftRun.budget
    refine ⟨outA,outB,aEvents ++ resumeTrace a ++ events,
      ⟨(aStep.path.append aPath).append leftRun.path,leftRun.exit,?_,leftRun.status,leftRun.output⟩,
      ⟨bCombined,rightRun.exit,?_,rightRun.status,rightRun.output⟩⟩
    all_goals rw [List.length_append,List.length_append];omega

#print axioms decoder_pair
end Crypto.Kzg.BlobToPoly.X86_64
