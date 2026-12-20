import Proofs.BlsFastAggregateVerifyCached.RISCVStatus

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute lift_execute)

open Crypto.BlsFastAggregateVerifyCached.Image

theorem status_checked : checkFragment 206 (statusGate.map Op.core) = true := by
  decide +kernel

structure StatusAccess (s : CPU) : Prop where
  offset : (Access.read (s.reg 26) .double).permitted s.mem = true

theorem StatusAccess.grants {s : CPU} (h : StatusAccess s) : DataGrants (statusGate.map Op.core) s := by
  apply data_from_rows
  have trace : observations (statusGate.map Op.core) s = statusLog s := by
    rw [← status_events]
    rfl
  intro row here a hit
  rw [trace] at here
  simp only [statusLog,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl <;>
    simp only [List.drop_succ_cons,List.drop_zero,List.mem_singleton,List.not_mem_nil] at hit
  all_goals subst a
  · exact h.offset

theorem status_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 206#64) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s)
    (data : DataGrants (statusGate.map Op.core) s) :
    Replay base s (statusLog s) (tagged s) := by
  have path := fragment_replay status_checked pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded (statusGate.map Op.core) s = tagged s := by
    change execute (statusGate.map Op.core) s = _
    rw [lift_execute,status_effect]
  have trace : observations (statusGate.map Op.core) s = statusLog s := by
    rw [← status_events]
    rfl
  rw [exec,trace] at path
  exact path

#print axioms status_checked
#print axioms StatusAccess.grants
#print axioms status_linked

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Wrapper
