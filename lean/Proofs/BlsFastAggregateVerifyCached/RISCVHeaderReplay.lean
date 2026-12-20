import Proofs.BlsFastAggregateVerifyCached.RISCVPrologue
import Proofs.BlsFastAggregateVerifyCached.RISCVGate

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute lift_execute)

open Crypto.BlsFastAggregateVerifyCached.Image

theorem gate_checked : checkFragment 28 (gate.map Op.core) = true := by
  decide +kernel

#print axioms gate_checked

structure HeaderAccess (s : CPU) : Prop where
  msg : (Access.read (s.reg 13 + 16) .double).permitted s.mem = true
  scratch : (Access.read (s.reg 15) .double).permitted s.mem = true

theorem data_from_rows (s : CPU) (ops : List Op)
    (access : ∀ row ∈ observations ops s, ∀ a ∈ row.drop 1, a.permitted s.mem = true) :
    DataGrants ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih =>
    exact ⟨List.all_eq_true.mpr (access _ List.mem_cons_self),
      ih _ (fun row h a hit => op.permitted_after s a (access row (List.mem_cons_of_mem _ h) a hit))⟩

theorem HeaderAccess.grants {s : CPU} (h : HeaderAccess s) : DataGrants (gate.map Op.core) s := by
  apply data_from_rows
  have trace : observations (gate.map Op.core) s = gateLog s := by
    rw [← gate_events]
    rfl
  intro row here a hit
  rw [trace] at here
  simp only [gateLog,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.drop_succ_cons,List.drop_zero,List.mem_singleton,List.not_mem_nil] at hit
  all_goals subst a
  · exact h.msg
  · exact h.scratch

theorem header_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 28#64) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s)
    (data : DataGrants (gate.map Op.core) s) :
    Replay base s (gateLog s) (afterGate s) := by
  have path := fragment_replay gate_checked pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded (gate.map Op.core) s = afterGate s := by
    change execute (gate.map Op.core) s = _
    rw [lift_execute,gate_effect]
  have trace : observations (gate.map Op.core) s = gateLog s := by
    rw [← gate_events]
    rfl
  rw [exec,trace] at path
  exact path

#print axioms data_from_rows
#print axioms HeaderAccess.grants
#print axioms header_linked

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Wrapper
