import Proofs.BlsHashToG2Point.RISCVPrologue

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)

theorem data_from_rows (s : CPU) (ops : List Op)
    (access : ∀ row ∈ observations ops s, ∀ a ∈ row.drop 1, a.permitted s.mem = true) :
    DataGrants ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih =>
    exact ⟨List.all_eq_true.mpr (access _ List.mem_cons_self),
      ih _ (fun row h a hit => op.permitted_after s a (access row (List.mem_cons_of_mem _ h) a hit))⟩

theorem HeaderAccess.grants {s : CPU} (h : HeaderAccess s) : DataGrants (header.map Op.core) s := by
  apply data_from_rows
  have trace : observations (header.map Op.core) s = headerEvents s := by
    rw [← header_events]
    rfl
  intro row here a hit
  rw [trace] at here
  simp only [headerEvents,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.drop_succ_cons,List.drop_zero,List.mem_singleton,List.not_mem_nil] at hit
  all_goals subst a
  · exact h.length
  · exact h.output
  · exact h.msg
  · exact h.dst
  · exact h.scratch

#print axioms data_from_rows
#print axioms HeaderAccess.grants

end Crypto.BlsHashToG2Point.RISCV64.Wrapper
