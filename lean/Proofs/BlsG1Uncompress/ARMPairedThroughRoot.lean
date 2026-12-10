import Proofs.BlsG1Uncompress.ARMPairedAddition
import Proofs.BlsG1Uncompress.ARMPairedRoot
import Proofs.BlsG1Uncompress.ARMThroughRoot

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE toLE_ofLE)

private theorem rhs_canonical (x : FieldElement) : ofLE (rhs x) < modulus := by
  change ofLE (toLE 48 (BlsFpAdd.reference (cubeBytes x) (toLE 48 fourValue))) < modulus
  unfold BlsFpAdd.reference
  rw [ofLE_toLE, Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide +kernel : 0 < modulus)).trans
    (by decide +kernel : modulus < 256 ^ 48))]
  exact Nat.mod_lt _ (by decide +kernel)

private theorem finish_root {base : Address} (c : Invocation base) {s out : State} {x : FieldElement}
    (plus : ThroughAddition base c.cpu s x) (root : RootOutcome base c.cpu s out)
    {events : List InstructionObservation} (path : LinkedExecution (imageAt base) s events out) :
    ThroughRoot base c.cpu out x := by
  have keep (p : Address) (outside : ¬(frame c.cpu).Contains p) :=
    root.frame p (fun held => outside (local_inside c 0 1136 (by decide) held))
      (fun held => outside (local_inside c 1184 48 (by decide) held))
  have ctx := plus.context.advance path
    (fun p h => keep p (fun hit => c.separated p (.inr hit) (.inl h)))
    (fun p ⟨kind, h⟩ => keep p (fun hit => c.separated p (.inr hit) (.inr (.inr ⟨kind, h⟩))))
  have xWords : readWords out.mem (xArea c.cpu).base = readWords s.mem (xArea c.cpu).base := by
    apply words_of_same_cells (xArea c.cpu) (local_valid c 1136 48 (by decide)) (Nat.le_refl 48)
    intro p held
    exact root.frame p (fun h => local_disjoint c 0 1136 1136 48 (by decide) (by decide) p ⟨h, held⟩)
      (fun h => local_disjoint c 1136 48 1184 48 (by decide) (by decide) p ⟨held, h⟩)
  refine ⟨root.cursor, ctx, ?_, ?_, ?_, ?_, ?_⟩
  · rw [root.status, plus.rhsValue]
    rfl
  · rw [xWords, plus.xBytes]
  · intro n accepted
    have words := root.root n (by rw [plus.rhsValue]; exact accepted)
    rw [← words, ← ofLE_words, toLE_ofLE]
  · intro p held
    have noSqrt (h : (sqrtFrame c.cpu).Contains p) : False :=
      local_disjoint c 0 1136 1344 96 (by decide) (by decide) p ⟨h, held⟩
    have noY (h : (yArea c.cpu).Contains p) : False :=
      local_disjoint c 1184 48 1344 96 (by decide) (by decide) p ⟨h, held⟩
    exact (root.frame p noSqrt noY).trans (plus.saved p held)
  · intro p outside
    exact (keep p outside).trans (plus.frame p outside)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem paired_through_root {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    {x : FieldElement} (valid : BlsFpFromBytes.reference (clearedEncoding a.cpu) = some x) :
    ∃ outA outB events,
      events.length ≤ 956 + Crypto.BlsFpFromBytes.StandardARM64.stepBound + Crypto.BlsFpAdd.ARM64.Standard.standardCode.length +
        Crypto.BlsFpSqrt.ARM64.Standard.instructionBound ∧
      LinkedExecution (imageAt base) a.cpu events outA ∧ LinkedExecution (imageAt base) b.cpu events outB ∧
      ThroughRoot base a.cpu outA x ∧ ThroughRoot base b.cpu outB x := by
  obtain ⟨sa, sb, head, headBound, pathA, pathB, plusA, plusB⟩ :=
    paired_through_addition a b same compressed finite valid
  have canonicalA : (readWords sa.mem (rhsArea a.cpu).base).value < modulus := by
    rw [plusA.rhsValue]; exact rhs_canonical x
  have canonicalB : (readWords sb.mem (rhsArea b.cpu).base).value < modulus := by
    rw [plusB.rhsValue]; exact rhs_canonical x
  have inputSame : (readWords sa.mem (rhsArea a.cpu).base).value =
      (readWords sb.mem (rhsArea b.cpu).base).value := plusA.rhsValue.trans plusB.rhsValue.symm
  obtain ⟨outA, outB, tail, bound, rootA, rootB, resultA, resultB⟩ :=
    paired_root_call a b plusA.cursor plusB.cursor plusA.context plusB.context same.stack canonicalA canonicalB inputSame
  refine ⟨outA, outB, _, ?_, pathA.append rootA, pathB.append rootB,
    finish_root a plusA resultA rootA, finish_root b plusB resultB rootB⟩
  rw [List.length_append]
  omega

end Crypto.BlsG1Uncompress.ARM64
