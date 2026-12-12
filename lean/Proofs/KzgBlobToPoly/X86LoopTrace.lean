import Proofs.KzgBlobToPoly.X86Trace
import Proofs.KzgBlobToPoly.X86Schedule

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.Kzg.FrFromBytes (parse)

private theorem Iteration.accept_status {base : Val} {c : Invocation base} {s out : Cpu}
    {i : Nat} {events : List Event} (progress : Progress c s i)
    (step : Iteration c s out i events) (inside : i < (outputs c).length) :
    out.regs.get .rax = 0 := by
  have index := Nat.lt_of_lt_of_le inside (outputs_bounded c)
  have outcome := (congrArg parse (input_preserved index progress.keptInput)).trans (parse_accepts c inside)
  rw [getElem?_pos (outputs c) i inside] at outcome
  rw [step.status, Crypto.Kzg.FrFromBytes.status, outcome]
  rfl

private theorem Iteration.reject_status {base : Val} {c : Invocation base} {s out : Cpu}
    {i : Nat} {events : List Event} (progress : Progress c s i)
    (step : Iteration c s out i events) (firstBad : i = (outputs c).length) (index : i < c.n) :
    out.regs.get .rax = 10 := by
  have outcome := (congrArg parse (input_preserved index progress.keptInput)).trans (parse_rejects c firstBad index)
  rw [step.status, Crypto.Kzg.FrFromBytes.status, outcome]
  rfl

structure MatchedLoop {base : Val} (c d : Invocation base) (s t a b : Cpu)
    (events : List Event) : Prop where
  left : LinkedReplay (family base) c.authority s events a
  right : LinkedReplay (family base) d.authority t events b
  leftExit : ExitPoint c a
  rightExit : ExitPoint d b
  leftOutput : Progress c a (outputs c).length
  rightOutput : Progress d b (outputs d).length

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4500000 in
theorem loop_matched {base : Val} {c d : Invocation base} (same : SamePublic c d)
    {s t : Cpu} {i : Nat} (left : Cursor c s i) (right : Cursor d t i)
    (progressA : Progress c s i) (progressB : Progress d t i) (validSoFar : i ≤ (outputs c).length) :
    ∃ a b events, MatchedLoop c d s t a b events := by
  have equalLength := congrArg List.length same.outputs
  induction fuel : (outputs c).length - i generalizing s t i with
  | zero =>
    have stopped : i = (outputs c).length := by omega
    have stoppedB := stopped.trans equalLength
    by_cases complete : i = c.n
    · have leftLast : Cursor c s c.n := complete ▸ left
      have rightLast : Cursor d t d.n := (complete.trans same.count) ▸ right
      obtain ⟨aPath, aExit, _, aMem⟩ := exit_on_success leftLast progressA.resources
      obtain ⟨bPath, bExit, _, bMem⟩ := exit_on_success rightLast progressB.resources
      have eq := success_matched same left right complete
      rw [← eq] at bPath
      exact ⟨_, _, successfulTailTrace s, aPath, bPath, aExit, bExit, stopped ▸ progressA.with_memory aMem,
        stoppedB ▸ progressB.with_memory bMem⟩
    · have hi : i < c.n := by have := outputs_bounded c; omega
      have hiB : i < d.n := same.count ▸ hi
      obtain ⟨a, aEvents, aStep⟩ := iteration left hi progressA.resources
      obtain ⟨b, bEvents, bStep⟩ := iteration right hiB progressB.resources
      have eq := Iteration.matched same left right hi progressA progressB aStep bStep
      have aProgress := progressA.reject aStep stopped hi
      have bProgress := progressB.reject bStep stoppedB hiB
      have aCode := aStep.reject_status progressA stopped hi
      have bCode := bStep.reject_status progressB stoppedB hiB
      obtain ⟨aPath, aExit, _, aMem⟩ := exit_on_reject left aStep aProgress.resources aCode
      obtain ⟨bPath, bExit, _, bMem⟩ := exit_on_reject right bStep bProgress.resources bCode
      have tailEq := failure_matched (aStep.returned.trans bStep.returned.symm) aStep.live bStep.live
      have bCombined := bStep.path.append bPath
      rw [← eq, ← tailEq] at bCombined
      exact ⟨_, _, aEvents ++ failingTailTrace a, aStep.path.append aPath, bCombined, aExit, bExit,
        stopped ▸ aProgress.with_memory aMem, stoppedB ▸ bProgress.with_memory bMem⟩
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
    have aCode := aStep.accept_status progressA inside
    have bCode := bStep.accept_status progressB insideB
    obtain ⟨aPath, aNext, aMem⟩ := resume left aStep aProgress.resources aCode
    obtain ⟨bPath, bNext, bMem⟩ := resume right bStep bProgress.resources bCode
    have site : a.rip + 16#64 = base + 66#64 := by rw [aStep.returned, BitVec.add_assoc]; rfl
    have canonicalEdge : canonical (a.rip + 16#64) = true :=
      site.symm ▸ canonical_site c .wrapper 66 (by decide +kernel)
    have tailEq := resume_matched (aStep.returned.trans bStep.returned.symm) aStep.live bStep.live canonicalEdge aCode bCode
    obtain ⟨outA, outB, events, more⟩ := ih aNext bNext (aProgress.with_memory aMem)
      (bProgress.with_memory bMem) (by omega) (by omega)
    have bCombined := (bStep.path.append bPath).append more.right
    rw [← eq, ← tailEq] at bCombined
    exact ⟨outA, outB, aEvents ++ resumeTrace a ++ events, (aStep.path.append aPath).append more.left,
      bCombined, more.leftExit, more.rightExit, more.leftOutput, more.rightOutput⟩

theorem paired {base : Val} {c d : PhysicalInvocation base} (same : SamePublic c.borrowed d.borrowed)
    (envA : c.Environment) (envB : d.Environment) :
    ∃ outA outB events, LinkedSchedule (family base) c.authority envA 0 c.cpu events outA ∧
      LinkedSchedule (family base) d.authority envB 0 d.cpu events outB := by
  have startA := entry_path c.borrowed
  have startB := entry_path d.borrowed
  obtain ⟨a, b, body, loop⟩ := loop_matched same (initialized c.borrowed) (initialized d.borrowed)
    (progress_start c.borrowed) (progress_start d.borrowed) (Nat.zero_le _)
  have lastA := (finish loop.leftExit loop.leftOutput).1
  have lastB := (finish loop.rightExit loop.rightOutput).1
  have walkA := (startA.append loop.left).append lastA
  have walkB := (startB.append loop.right).append lastB
  rw [← entry_matched same, ← leave_matched same loop.leftExit loop.rightExit] at walkB
  obtain ⟨endA, runA, _⟩ := schedule_path c envA walkA
  obtain ⟨endB, runB, _⟩ := schedule_path d envB walkB
  exact ⟨{returned a with mem := endA}, {returned b with mem := endB}, _, runA, runB⟩

end Crypto.Kzg.BlobToPoly.X86_64
