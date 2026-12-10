import Proofs.BlsG1Uncompress.ARMPairedCube
import Proofs.BlsG1Uncompress.ARMAddition
import Proofs.BlsG1Uncompress.Arithmetic

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

private theorem fits_modulus : modulus < 256 ^ 48 := by decide +kernel
private theorem positive_modulus : 0 < modulus := by decide +kernel

private theorem cube_canonical (x : FieldElement) : ofLE (cubeBytes x) < modulus := by
  unfold cubeBytes BlsFpMul.referenceBytes
  rw [ofLE_toLE]
  unfold BlsFpMul.referenceValue
  rw [Nat.mod_eq_of_lt ((Nat.mod_lt _ positive_modulus).trans fits_modulus)]
  exact Nat.mod_lt _ positive_modulus

private theorem rhs_formula (x : FieldElement) :
    ofLE (rhs x) = (ofLE (cubeBytes x) + fourValue) % modulus := by
  change ofLE (toLE 48 (BlsFpAdd.reference (cubeBytes x) (toLE 48 fourValue))) = _
  unfold BlsFpAdd.reference
  rw [ofLE_toLE, Nat.mod_eq_of_lt ((Nat.mod_lt _ positive_modulus).trans fits_modulus), ofLE_toLE]
  have fourFits : fourValue < 256 ^ 48 := (Nat.mod_lt _ positive_modulus).trans fits_modulus
  rw [Nat.mod_eq_of_lt fourFits]

structure ThroughAddition (base : Address) (origin out : State) (x : FieldElement) : Prop where
  cursor : Cursor base origin out CallSite.sqrt.start
  context : Context base origin out
  xBytes : (readWords out.mem (xArea origin).base).bytes = x
  rhsValue : (readWords out.mem (rhsArea origin).base).value = ofLE (rhs x)
  saved : ∀ p, (saveArea origin).Contains p → out.mem.cells p = (frameMem origin 96#64).cells p
  frame : ∀ p, ¬(frame origin).Contains p → out.mem.cells p = origin.mem.cells p

private theorem finish_add {base : Address} (c : Invocation base) {s out : State} {x : FieldElement}
    (cube : ThroughCube base c.cpu s x) (plus : AddResult base c.cpu s out)
    {events : List InstructionObservation} (path : LinkedExecution (imageAt base) s events out) :
    ThroughAddition base c.cpu out x := by
  have cv : (readWords s.mem (yArea c.cpu).base).value = ofLE (cubeBytes x) := by
    rw [← ofLE_words, cube.cube]
  have keep (p : Address) (outside : ¬(frame c.cpu).Contains p) :=
    plus.frame p (fun held => outside (local_inside c 1280 48 (by decide) held))
  have ctx := cube.context.advance path
    (fun p h => keep p (fun hit => c.separated p (.inr hit) (.inl h)))
    (fun p ⟨kind, h⟩ => keep p (fun hit => c.separated p (.inr hit) (.inr (.inr ⟨kind, h⟩))))
  refine ⟨plus.cursor, ctx, ?_, ?_, ?_, ?_⟩
  · have unchanged : readWords out.mem (xArea c.cpu).base = readWords s.mem (xArea c.cpu).base := by
      apply words_of_same_cells (xArea c.cpu) (local_valid c 1136 48 (by decide)) (Nat.le_refl 48)
      intro p held
      exact plus.frame p (fun h => local_disjoint c 1136 48 1280 48 (by decide) (by decide) p ⟨held, h⟩)
    rw [unchanged, cube.xBytes]
  · rw [plus.value, cv, rhs_formula]
  · intro p held
    exact (plus.frame p (fun h => local_disjoint c 1280 48 1344 96 (by decide) (by decide) p ⟨h, held⟩)).trans (cube.saved p held)
  · intro p outside
    exact (keep p outside).trans (cube.frame p outside)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3500000 in
theorem paired_through_addition {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    {x : FieldElement} (valid : BlsFpFromBytes.reference (clearedEncoding a.cpu) = some x) :
    ∃ outA outB events,
      events.length ≤ 953 + Crypto.BlsFpFromBytes.StandardARM64.stepBound + Crypto.BlsFpAdd.ARM64.Standard.standardCode.length ∧
      LinkedExecution (imageAt base) a.cpu events outA ∧ LinkedExecution (imageAt base) b.cpu events outB ∧
      ThroughAddition base a.cpu outA x ∧ ThroughAddition base b.cpu outB x := by
  obtain ⟨sa, sb, head, bound, pathA, pathB, cubeA, cubeB⟩ := paired_through_cube a b same compressed finite valid
  have canonicalA : (readWords sa.mem (yArea a.cpu).base).value < modulus := by
    rw [← ofLE_words, cubeA.cube]; exact cube_canonical x
  have canonicalB : (readWords sb.mem (yArea b.cpu).base).value < modulus := by
    rw [← ofLE_words, cubeB.cube]; exact cube_canonical x
  obtain ⟨outA, outB, tail, count, addA, addB, resultA, resultB⟩ :=
    paired_add_four a b cubeA.cursor cubeB.cursor cubeA.context cubeB.context same.stack canonicalA canonicalB
  refine ⟨outA, outB, _, ?_, pathA.append addA, pathB.append addB,
    finish_add a cubeA resultA addA, finish_add b cubeB resultB addB⟩
  rw [List.length_append, count]
  omega

end Crypto.BlsG1Uncompress.ARM64
