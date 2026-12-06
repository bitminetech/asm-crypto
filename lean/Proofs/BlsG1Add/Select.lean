import Proofs.BlsG1Add.Plan

set_option autoImplicit false

namespace Crypto.BlsG1Add

open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsG1Double (coordinates zero_predicate)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)
open scoped EthLib.Cryptography.Bls.Fp

/-- The source priority is the same for each output word and each ISA. -/
def select {α : Type} (firstInfinity secondInfinity sameU sameS : Bool)
    (first second generic doubled infinity : α) : α :=
  if firstInfinity then second
  else if secondInfinity then first
  else if sameU then (if sameS then doubled else infinity)
  else generic

theorem map_select {α β : Type} (f : α → β)
    (fi si u v : Bool) (p q g d z : α) :
    f (select fi si u v p q g d z) =
      select fi si u v (f p) (f q) (f g) (f d) (f z) := by
  cases fi <;> cases si <;> cases u <;> cases v <;> rfl

private theorem fromFp_injective : Function.Injective fromFp := by
  intro a b eq
  cases a with
  | mk a ha =>
    cases b with
    | mk b hb =>
      have same : a = b := EthLib.Cryptography.Montgomery.Limbs.val_injective eq
      cases same
      rfl

theorem equality_predicate (a b : Fp) :
    FieldOps.beq a b = (fromFp a == fromFp b) := by
  change a.beq b = (fromFp a == fromFp b)
  rw [Bool.eq_iff_iff, Fp.beq_iff, beq_iff_eq]
  exact ⟨congrArg fromFp, fun eq => fromFp_injective eq⟩

theorem select_matches_reference (p q : G1 Fp) :
    coordinates (G1.add p q) =
      select (fromFp p.z == 0) (fromFp q.z == 0)
        (fromFp (project p q).u1 == fromFp (project p q).u2)
        (fromFp (project p q).s1 == fromFp (project p q).s2)
        (coordinates p) (coordinates q) (coordinates (polynomial p q))
        (coordinates p.double) (coordinates (G1.zero : G1 Fp)) := by
  rw [selected_formula]
  simp only [zero_predicate, equality_predicate]
  exact map_select coordinates _ _ _ _ p q (polynomial p q) p.double G1.zero

abbrev Word := BitVec 64

def mask (b : Bool) : Word := if b then -1 else 0

/-- RV64's XOR/AND selection is equivalent to the register selections on ARM and x86. -/
theorem mask_select (b : Bool) (first second : Word) :
    first ^^^ ((first ^^^ second) &&& mask b) = (if b then second else first) := by
  cases b <;> simp [mask]
  change first ^^^ ((first ^^^ second) &&& BitVec.allOnes 64) = second
  rw [BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

def lane (value : Nat) (i : Fin 6) : Word := BitVec.ofNat 64 (value / 2^(64*i.val))

/-- Each read at a word index precedes its output write, so exact aliases use
the same sampled words as disjoint inputs. This lemma concerns the word
operation once the linked execution establishes those reads. -/
theorem select_lane (fi si u v : Bool) (p q g d z : Nat) (i : Fin 6) :
    lane (select fi si u v p q g d z) i =
      select fi si u v (lane p i) (lane q i) (lane g i) (lane d i) (lane z i) :=
  map_select (fun x => lane x i) fi si u v p q g d z

end Crypto.BlsG1Add
