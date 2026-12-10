import Proofs.BlsG1Uncompress.ARMAddition
import Proofs.BlsG1Uncompress.ARMRoot
import Proofs.BlsG1Uncompress.Arithmetic

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE toLE_ofLE)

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
  rw [ofLE_toLE, Nat.mod_eq_of_lt ((Nat.mod_lt _ positive_modulus).trans fits_modulus),
    ofLE_toLE]
  have fourFits : fourValue < 256 ^ 48 := (Nat.mod_lt _ positive_modulus).trans fits_modulus
  rw [Nat.mod_eq_of_lt fourFits]

def rootReference (x : FieldElement) : Option Nat := BlsFpSqrt.reference (ofLE (rhs x))

structure ThroughRoot (base : Address) (origin out : State) (x : FieldElement) : Prop where
  cursor : Cursor base origin out (CallSite.sqrt.offset + 4)
  context : Context base origin out
  status : out.readReg64 .x0 = BitVec.ofNat 64 (BlsFpSqrt.status (rootReference x))
  xBytes : (readWords out.mem (xArea origin).base).bytes = x
  yBytes : ∀ root, rootReference x = some root → (readWords out.mem (yArea origin).base).bytes = toLE 48 root
  saved : ∀ p, (saveArea origin).Contains p → out.mem.cells p = (frameMem origin 96#64).cells p
  frame : ∀ p, ¬(frame origin).Contains p → out.mem.cells p = origin.mem.cells p

private theorem rhs_separate_root {base : Address} (c : Invocation base) :
    (sqrtFrame c.cpu).Disjoint (xArea c.cpu) :=
  local_disjoint c 0 1136 1136 48 (by decide) (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4100000 in
theorem through_root {base : Address} (c : Invocation base) {x : FieldElement}
    (compressed : (wireHeader c.cpu).getLsbD 7 = true) (finite : (wireHeader c.cpu).getLsbD 6 = false)
    (valid : BlsFpFromBytes.reference (clearedEncoding c.cpu) = some x) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ ThroughRoot base c.cpu out x := by
  obtain ⟨cubed, _, before, cube⟩ := through_cube c compressed finite valid
  have cv : (readWords cubed.mem (yArea c.cpu).base).value = ofLE (cubeBytes x) := by
    rw [← ofLE_words, cube.cube]
  obtain ⟨rhsState, _, addition, plus⟩ := add_four c cube.cursor cube.context
    (by rw [cv]; exact cube_canonical x)
  have rhsEq : (readWords rhsState.mem (rhsArea c.cpu).base).value = ofLE (rhs x) := by
    rw [plus.value, cv, rhs_formula]
  have keepAdd (p : Address) (outside : ¬(frame c.cpu).Contains p) :=
    plus.frame p (fun held => outside (local_inside c 1280 48 (by decide) held))
  have addContext := cube.context.advance addition
    (fun p h => keepAdd p (fun hit => c.separated p (.inr hit) (.inl h)))
    (fun p ⟨kind, h⟩ => keepAdd p (fun hit => c.separated p (.inr hit) (.inr (.inr ⟨kind, h⟩))))
  obtain ⟨out, _, sqrtRun, root⟩ := root_call c plus.cursor addContext
    (by rw [rhsEq, rhs_formula]; exact Nat.mod_lt _ positive_modulus)
  have keepRoot (p : Address) (outside : ¬(frame c.cpu).Contains p) :=
    root.frame p (fun held => outside (local_inside c 0 1136 (by decide) held))
      (fun held => outside (local_inside c 1184 48 (by decide) held))
  have finalContext := addContext.advance sqrtRun
    (fun p h => keepRoot p (fun hit => c.separated p (.inr hit) (.inl h)))
    (fun p ⟨kind, h⟩ => keepRoot p (fun hit => c.separated p (.inr hit) (.inr (.inr ⟨kind, h⟩))))
  have xWords : readWords out.mem (xArea c.cpu).base = readWords cubed.mem (xArea c.cpu).base := by
    apply words_of_same_cells (xArea c.cpu) (local_valid c 1136 48 (by decide)) (Nat.le_refl 48)
    intro p held
    refine (root.frame p (fun h => rhs_separate_root c p ⟨h, held⟩) (fun h => ?_)).trans
      (plus.frame p (fun h => local_disjoint c 1136 48 1280 48 (by decide) (by decide) p ⟨held, h⟩))
    exact local_disjoint c 1136 48 1184 48 (by decide) (by decide) p ⟨held, h⟩
  refine ⟨out, _, (before.append addition).append sqrtRun, ⟨root.cursor, finalContext, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [root.status, rhsEq]
    rfl
  · rw [xWords, cube.xBytes]
  · intro n accepted
    have words := root.root n (by rw [rhsEq]; exact accepted)
    rw [← words, ← ofLE_words, toLE_ofLE]
  · intro p held
    have noSqrt (h : (sqrtFrame c.cpu).Contains p) : False :=
      local_disjoint c 0 1136 1344 96 (by decide) (by decide) p ⟨h, held⟩
    have noY (h : (yArea c.cpu).Contains p) : False :=
      local_disjoint c 1184 48 1344 96 (by decide) (by decide) p ⟨h, held⟩
    have noRhs (h : (rhsArea c.cpu).Contains p) : False :=
      local_disjoint c 1280 48 1344 96 (by decide) (by decide) p ⟨h, held⟩
    exact (root.frame p noSqrt noY).trans ((plus.frame p noRhs).trans (cube.saved p held))
  · intro p outside
    exact (keepRoot p outside).trans ((keepAdd p outside).trans (cube.frame p outside))

end Crypto.BlsG1Uncompress.ARM64
