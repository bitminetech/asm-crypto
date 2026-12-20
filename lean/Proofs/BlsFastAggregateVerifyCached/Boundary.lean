import Proofs.BlsFastAggregateVerifyCached.SumState

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.Table

open Crypto.Baseline (Address)


variable {t : Table} {m : Arm64.Memory} {keys : KeyTable} {c : Cache}
  {n i : Nat} {tail : List Nat}

theorem index_next (t : Table) (n : Nat) :
    (t.index n).base + 8#64 = (t.index (n+1)).base := by
  rw [index_address,index_address,BitVec.ofNat_add,BitVec.add_mul,BitVec.add_assoc]
  simp

theorem active_index (h : t.indices.drop n = i :: tail) :
    ∃ hn : n < t.indices.length, t.indices[n] = i := by
  have z : t.indices[n]? = some i := by
    have k := congrArg List.head? h
    simpa using k
  exact List.getElem?_eq_some_iff.mp z

theorem member_of_drop (h : t.indices.drop n = i :: tail) : i ∈ t.indices := by
  obtain ⟨hn,eq⟩ := active_index h
  rw [← eq]
  exact List.getElem_mem _

theorem Encoding.current (e : t.Encoding keys c m) (h : t.indices.drop n = i :: tail) :
    m.read64 (t.index n).base = BitVec.ofNat 64 i := by
  obtain ⟨hn,eq⟩ := active_index h
  rw [e.indices _ hn,eq]

theorem Encoding.test (e : t.Encoding keys c m) (v : t.Valid)
    (h : t.indices.drop n = i :: tail) :
    (m.read64 (t.index n).base).toNat < (m.read64 (t.cache.base+24#64)).toNat ↔ i < t.count := by
  rw [e.current h,e.count,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (v.indicesSmall _ (member_of_drop h)),Nat.mod_eq_of_lt v.small.1]

theorem remaining_one (v : t.Valid) (h : n + (i :: tail).length = t.indices.length) :
    (BitVec.ofNat 64 (i :: tail).length).toNat ≤ 1 ↔ tail = [] := by
  have small := v.small.2
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),List.length_cons]
  simp

theorem drop_next (h : t.indices.drop n = i :: tail) : t.indices.drop (n+1) = tail := by
  rw [← List.drop_drop,h]
  rfl

#print axioms index_next
#print axioms active_index
#print axioms member_of_drop
#print axioms Encoding.current
#print axioms Encoding.test
#print axioms remaining_one
#print axioms drop_next

end Crypto.BlsFastAggregateVerifyCached.Table
