import Proofs.BlsFastAggregateVerifyCached.Answer
import Proofs.BlsFastAggregateVerifyCached.Memory

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open EthLib.Cryptography.Bls (G1 Fp)

variable {keys others : KeyTable} {count : Nat} {indices : List Nat}

def Selected (keys others : KeyTable) (count : Nat) (indices : List Nat) :=
  ∀ i ∈ indices, i < count → keys i = others i

theorem Selected.aggregate_eq (h : Selected keys others count indices) :
    aggregate keys count G1.zero 0 indices = aggregate others count G1.zero 0 indices := by
  unfold aggregate
  split
  · rename_i all
    have eq : indices.map keys = indices.map others :=
      List.map_congr_left (fun i hi => h i hi (of_decide_eq_true (List.all_eq_true.mp all i hi)))
    rw [eq]
  · rfl

theorem Selected.visit_eq (h : Selected keys others count indices) (c : Cache) :
    visit keys count indices c = visit others count indices c := by
  induction indices generalizing c with
  | nil => rfl
  | cons i tail ih =>
    rw [visit,visit]
    by_cases ok : i < count
    · have e := h i (by simp) ok
      have u : updated keys c i = updated others c i := by unfold updated;rw [e]
      rw [if_pos ok,if_pos ok,e,u]
      cases G1.keyValidatePoint (others i) with
      | error => rfl
      | ok => exact ih (fun j hj => h j (List.mem_cons_of_mem i hj)) _
    · rw [if_neg ok,if_neg ok]

theorem Table.Encoding.change_keys {t : Table} {c : Cache} {m : Arm64.Memory}
    (e : t.Encoding others c m) (h : Selected keys others t.count t.indices) :
    t.Encoding keys c m :=
  { e with key := fun i hi => (e.key i hi).trans (h i hi.1 hi.2).symm }

#print axioms Selected.aggregate_eq
#print axioms Selected.visit_eq
#print axioms Table.Encoding.change_keys

end Crypto.BlsFastAggregateVerifyCached
