import Proofs.BlsG1Uncompress.ARMPairedThroughSign
import Proofs.BlsG1Uncompress.ARMPairedSelectRoot

namespace Crypto.BlsG1Uncompress.ARM64

open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement)

theorem paired_through_select {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    {x : FieldElement} {root : Nat} (decoded : BlsFpFromBytes.reference (clearedEncoding a.cpu) = some x)
    (accepted : rootReference x = some root) :
    ∃ outA outB events,
      events.length ≤ 1495 + Crypto.BlsFpFromBytes.StandardARM64.stepBound + Crypto.BlsFpAdd.ARM64.Standard.standardCode.length +
        Crypto.BlsFpSqrt.ARM64.Standard.instructionBound + Crypto.BlsFpNeg.ARM64.Standard.Actual.fullCode.length ∧
      LinkedExecution (imageAt base) a.cpu events outA ∧ LinkedExecution (imageAt base) b.cpu events outB ∧
      ∃ s t, ThroughSign base a.cpu s x root ∧ ThroughSign base b.cpu t x root ∧
        ChosenRoot base a.cpu s outA root ∧ ChosenRoot base b.cpu t outB root := by
  obtain ⟨s, t, head, bound, runA, runB, signA, signB⟩ :=
    paired_through_sign a b same compressed finite decoded accepted
  obtain ⟨outA, outB, tail, tailBound, selectA, selectB, chosenA, chosenB⟩ :=
    paired_select_root a b same signA signB (root_canonical accepted)
  refine ⟨outA, outB, _, ?_, runA.append selectA, runB.append selectB, s, t, signA, signB, chosenA, chosenB⟩
  rw [List.length_append]
  omega

end Crypto.BlsG1Uncompress.ARM64
