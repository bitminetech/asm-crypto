import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMIndexSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)

namespace IndexMark
variable {s u : State} {b : Buffers} {q : Request} {base : Address}
  {stk : Region} {fixed : Region → Prop} {labels : List (IndexMark q)}

theorem running {xs : List (IndexMark q × State)} (walk : Journey base b q s xs u)
    (live : s.status = .Running) :
    ∀ z ∈ xs.map erase, (z.1.eval z.2).status = .Running := by
  induction walk with
  | nil => simp
  | cons step _ ih =>
    have next := step.2.2.status.trans live
    intro z hit
    rcases List.mem_cons.mp hit with rfl|later
    · exact next
    · exact ih next _ later

theorem Recorded.replay (h : Recorded base b q s labels u)
    (v : b.Valid q) (live : s.status = .Running) (code : (imageAt base .wrapper).CodeLoaded s.mem)
    (rights : AccessRights b stk fixed s)
    (rom : ∀ j < 624, (ownership b stk fixed).protected (base + BitVec.ofNat 64 j)) :
    let es := labels.flatMap (publicEvents b base (s.sp))
    ReplayAt base s es u ∧ Allowed (ownership b stk fixed) es ∧ es.length ≤ labels.length * 32 := by
  dsimp only
  have read := readable v rights
  obtain ⟨steady,xs,walk,rfl⟩ := h
  have obs := history walk read
  have replay : ReplayAt base s (Walk.trace Block.trace (xs.map erase)) u := by
    refine path_replay (path walk) (steady.status.trans live) ?_
    intro block t seen
    refine ⟨?_,running walk live _ seen⟩
    obtain ⟨⟨j,z⟩,member,eq⟩ := List.mem_map.mp seen
    have cpu : z = t := congrArg Prod.snd eq
    subst t
    have mem : z.mem = s.mem := (along walk _ member).1
    rw [mem]
    exact code
  have bound := Walk.bounded Block.trace Block.trace_bound (xs.map erase)
  rw [obs,List.length_map] at bound
  rw [obs] at replay
  refine ⟨replay,?_,by simpa only [List.length_map] using bound⟩
  intro e hit
  obtain ⟨j,_,member⟩ := List.mem_flatMap.mp hit
  exact within rom v _ j e member

#print axioms Recorded.replay
end IndexMark
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
