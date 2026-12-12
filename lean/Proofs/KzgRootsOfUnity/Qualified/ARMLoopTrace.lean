import Proofs.KzgRootsOfUnity.Qualified.ARMLoop
import Proofs.KzgRootsOfUnity.Qualified.ARMIterationTrace
import Proofs.KzgRootsOfUnity.ARMDeterministic

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64 (State)
open Crypto.Kzg.RootsOfUnity.ARM64 (get_same_length)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)

private theorem loop_trace {base : Word} {order i : Nat} {s t : State}
    (a : LoopInputs base s order i) (b : LoopInputs base t order i) (same : SameLoopInputs s t) :
    ∃ u v events, events.length = 227 * (order - i) + 2 ∧
      LinkedExecution (imageAt base) s events u ∧ LinkedExecution (imageAt base) t events v := by
  have go (n : Nat) : ∀ {j : Nat} {before other : State}, order - j = n →
      LoopInputs base before order j → LoopInputs base other order j → SameLoopInputs before other →
      ∃ u v events, events.length = 227 * (order - j) + 2 ∧
        LinkedExecution (imageAt base) before events u ∧ LinkedExecution (imageAt base) other events v := by
    induction n with
    | zero =>
      intro j before other remaining left right related
      have pathA := compare_path left.location left.rootCode left.live
      have pathB := compare_path right.location right.rootCode right.live
      rw [← compare_events left right related.1] at pathB
      exact ⟨_, _, _, by simp [decodedEvents_length, remaining], pathA, pathB⟩
    | succ n ih =>
      intro j before other remaining left right related
      have more : j < order := by omega
      have roundStep {x : State} (inputs : LoopInputs base x order j) :
          IterationFacts base x (iterationResult x) order j := by
        apply iteration inputs.location inputs.publicOrder inputs.index inputs.nonzero more
          inputs.machineBound inputs.live _ inputs.extent inputs.written inputs.pointValue (inputs.operands more)
        intro tag service
        rcases service with rfl | rfl
        · exact inputs.rootCode
        · exact inputs.multiplyCode
      have nextA := roundStep left
      have nextB := roundStep right
      have nextSame : SameLoopInputs (iterationResult before) (iterationResult other) :=
        ⟨nextA.sp.trans (related.1.trans nextB.sp.symm), nextA.dest.trans (related.2.trans nextB.dest.symm)⟩
      obtain ⟨first, firstLength, firstA, firstB⟩ := iteration_paired left right more related nextA nextB
      obtain ⟨u, v, rest, restLength, restA, restB⟩ := ih (by omega : order - (j + 1) = n)
        (left.after_iteration more nextA) (right.after_iteration more nextB) nextSame
      refine ⟨u, v, _, ?_, firstA.append restA, firstB.append restB⟩
      rw [List.length_append, firstLength, restLength, remaining, show order - (j + 1) = n by omega]
      omega
  exact go _ rfl a b same

theorem loop_paired {base : Word} {order i : Nat} {s t u v : State}
    (a : LoopInputs base s order i) (b : LoopInputs base t order i) (same : SameLoopInputs s t)
    (left : LoopResult base s u order i) (right : LoopResult base t v order i) :
    ∃ events, events.length = 227 * (order - i) + 2 ∧
      LinkedExecution (imageAt base) s events u ∧ LinkedExecution (imageAt base) t events v := by
  obtain ⟨afterA, afterB, events, length, aRun, bRun⟩ := loop_trace a b same
  obtain ⟨_, leftLength, leftRun⟩ := left.path
  obtain ⟨_, rightLength, rightRun⟩ := right.path
  obtain ⟨leftState, _⟩ := get_same_length aRun leftRun (length.trans leftLength.symm)
  obtain ⟨rightState, _⟩ := get_same_length bRun rightRun (length.trans rightLength.symm)
  rw [leftState] at aRun
  rw [rightState] at bRun
  exact ⟨events, length, aRun, bRun⟩

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
