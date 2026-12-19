import Proofs.BlsMillerLoop.Keep
import Proofs.BlsMillerLoop.Init

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

open Crypto.Poly1305 (Word)

/-- Entries start at the original array base, including while the machine walks a suffix. -/
def Rows (m : Arm64.Memory) (p : Word) (rs : List Row) : Prop :=
  ∀ i (h : i < rs.length), Stored m (addr p i) rs[i]

def Pairs (m : Arm64.Memory) (p : Word) (xs : List Pair) : Prop :=
  ∀ i (h : i < xs.length), readPair m (addr p i) = xs[i] ∧ xs[i].Valid

variable {m n : Arm64.Memory} {p : Word} {rs : List Row} {xs : List Pair}

theorem Rows.keep (h : Rows m p rs) (v : (table p rs.length).Valid)
    (k : Unchanged m n (table p rs.length)) : Rows n p rs := by
  intro i hi
  exact (h i hi).keep (row_valid v hi) (k.sub fun _ => row_inside v hi)

theorem Rows.inputs (h : Rows m p rs) : Pairs m p (rs.map Row.input) := by
  intro i hi
  have bound : i < rs.length := by simpa only [List.length_map] using hi
  rw [List.getElem_map]
  exact ⟨(h i bound).pair,(h i bound).valid⟩

theorem Pairs.unique {ys : List Pair} (h : Pairs m p xs) (k : Pairs m p ys)
    (len : xs.length = ys.length) : xs = ys := by
  apply List.ext_getElem len
  intro i hi hj
  exact (h i hi).1.symm.trans (k i hj).1

theorem Pairs.keep (h : Pairs m p xs) (v : (table p xs.length).Valid)
    (k : ∀ i, i < xs.length → Unchanged m n (source (addr p i))) : Pairs n p xs := by
  intro i hi
  exact ⟨((k i hi).pair (source_valid (row_valid v hi))).trans (h i hi).1,(h i hi).2⟩

theorem Pairs.seed (h : Pairs m p xs) (k : ∀ i, i < xs.length → Seed m n (addr p i)) :
    Rows n p (xs.map init) := by
  intro i hi
  have bound : i < xs.length := by simpa only [List.length_map] using hi
  obtain ⟨eq,v⟩ := h i bound
  rw [List.getElem_map,← eq]
  exact (k i bound).stored (eq.symm ▸ v)

theorem head_value {r : Row} {tail : List Row} {i : Nat} (zero : i = 0) (h : i < (r :: tail).length) :
    (r :: tail)[i] = r := by subst i;rfl

theorem after_head {r s : Row} {tail : List Row} {i : Nat} (pos : i ≠ 0)
    (hr : i < (r :: tail).length) (hs : i < (s :: tail).length) :
    (r :: tail)[i] = (s :: tail)[i] := by cases i with
  | zero => exact False.elim (pos rfl)
  | succ => rfl

theorem Rows.focus {left right : List Row} {r : Row} (h : Rows m p (left ++ r :: right)) :
    Stored m (addr p left.length) r := by
  have old := h left.length (by simp)
  rw [List.getElem_append_right (Nat.le_refl _),head_value (Nat.sub_self _)] at old
  exact old

def OutsideRow (m n : Arm64.Memory) (p : Word) (count i : Nat) : Prop :=
  ∀ x, (table p count).Contains x → ¬(target (addr p i)).Contains x → n.cells x = m.cells x

theorem OutsideRow.other {count i j : Nat} (h : OutsideRow m n p count i) (v : (table p count).Valid)
    (hi : i < count) (hj : j < count) (ne : i ≠ j) : Unchanged m n (record (addr p j)) := by
  intro x hx
  exact h x (row_inside v hj hx) fun hit =>
    rows_disjoint v hi hj ne x ⟨target_inside (row_valid v hi) hit,hx⟩

theorem OutsideRow.same {count i : Nat} (h : OutsideRow m n p count i) (v : (table p count).Valid)
    (hi : i < count) : Unchanged m n (source (addr p i)) := by
  intro x hx
  exact h x (row_inside v hi (source_inside hx)) fun hit => apart (row_valid v hi) x ⟨hx,hit⟩

theorem Rows.replace {left right : List Row} {r s : Row} (h : Rows m p (left ++ r :: right))
    (v : (table p (left.length + (right.length + 1))).Valid)
    (k : OutsideRow m n p (left.length + (right.length + 1)) left.length)
    (stored : Stored n (addr p left.length) s) : Rows n p (left ++ s :: right) := by
  intro j hj
  have hi : left.length < left.length + (right.length + 1) := by omega
  have h' : j < left.length + (right.length + 1) := by simpa only [List.length_append,List.length_cons] using hj
  by_cases eq : left.length = j
  · subst j
    rw [List.getElem_append_right (Nat.le_refl _),head_value (Nat.sub_self _)]
    exact stored
  have old := (h j (by simpa only [List.length_append,List.length_cons] using h')).keep
    (row_valid v h') (k.other v hi h' eq)
  by_cases a : j < left.length
  · rw [List.getElem_append_left a] at old ⊢
    exact old
  · have b : left.length ≤ j := by omega
    rw [List.getElem_append_right b] at old ⊢
    have nz : j - left.length ≠ 0 := by omega
    exact Eq.mpr (congrArg (Stored n (addr p j)) (after_head (r := s) (s := r) (tail := right) nz (by rw [List.length_cons];omega) (by rw [List.length_cons];omega))) old

#print axioms Rows.keep
#print axioms Rows.inputs
#print axioms Pairs.unique
#print axioms Pairs.keep
#print axioms Pairs.seed
#print axioms head_value
#print axioms after_head
#print axioms Rows.focus
#print axioms OutsideRow.other
#print axioms OutsideRow.same
#print axioms Rows.replace

end Crypto.BlsMillerLoop
