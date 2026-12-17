import Proofs.BlsG2Uncompress.ARMInfinityDispatchPair
import Proofs.BlsG2Uncompress.ARMInfinityResult

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)

private theorem same_infinity_publication {base : Address} {a b : State} (same : SamePublic a b) :
    infinityPublishEvents base a = infinityPublishEvents base b := by
  have sp : workingStack a = workingStack b := congrArg (· - 496#64) same.stack
  simp only [infinityPublishEvents, sp, same.returnAddress, outputCoordinate, zeroArea,
    Crypto.HMACSHA256.regionSlice, same.outputAddress]

theorem paired_accepted_infinity {base : Address} (a b : Invocation base)
    (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (infinity : (wireHeader a.cpu).getLsbD 6 = true)
    (valid : validInfinity a.cpu) :
    ∃ s t trace, trace.length ≤ 86 ∧
      LinkedExecution (imageAt base) a.cpu trace s ∧ LinkedExecution (imageAt base) b.cpu trace t ∧
      InfinityResult a s ∧ InfinityResult b t := by
  have header := same_wire_header same
  obtain ⟨s, pathA, factsA⟩ := accept_infinity_traced a compressed infinity valid
  obtain ⟨t, pathB, factsB⟩ := accept_infinity_traced b (header ▸ compressed) (header ▸ infinity)
    ((same_valid_infinity same).mp valid)
  refine ⟨s, t, _, ?_, pathA, ?_, factsA, factsB⟩
  · rw [List.length_append]
    change (infinityEntryEvents base a.cpu ++ infinityRouteEvents base a.cpu).length + 42 ≤ 86
    have bound := infinity_dispatch_bound base a.cpu compressed
    omega
  · rwa [same_infinity_dispatch same, same_infinity_publication same]

#print axioms paired_accepted_infinity

end Crypto.BlsG2Uncompress.ARM64
