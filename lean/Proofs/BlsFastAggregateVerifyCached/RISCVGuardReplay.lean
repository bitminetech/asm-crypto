import Proofs.BlsFastAggregateVerifyCached.RISCVGuard
import Proofs.BlsFastAggregateVerifyCached.RISCVHeaderReplay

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

theorem guard_checked : checkFragment 166 (guardCode.map Op.core) = true := by
  decide +kernel

structure GuardAccess (s : CPU) : Prop where
  offset : (Access.read (s.reg 18) .double).permitted s.mem = true
  count : (Access.read (s.reg 19+24) .double).permitted s.mem = true

theorem GuardAccess.grants {s : CPU} (h : GuardAccess s) : DataGrants (guardCode.map Op.core) s := by
  apply data_from_rows
  have trace : observations (guardCode.map Op.core) s = guardLog s := by
    rw [← guard_events]
    rfl
  intro row here a hit
  rw [trace] at here
  simp only [guardLog,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl | rfl | rfl <;>
    simp only [List.drop_succ_cons,List.drop_zero,List.mem_singleton,List.not_mem_nil] at hit
  all_goals subst a
  · exact h.offset
  · exact h.count

theorem guard_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 166#64) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s)
    (data : DataGrants (guardCode.map Op.core) s) :
    Replay base s (guardLog s) (guarded s) := by
  have path := fragment_replay guard_checked pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded (guardCode.map Op.core) s = guarded s := by
    change execute (guardCode.map Op.core) s = _
    rw [lift_execute,guard_effect]
  have trace : observations (guardCode.map Op.core) s = guardLog s := by
    rw [← guard_events]
    rfl
  rw [exec,trace] at path
  exact path

#print axioms guard_checked
#print axioms GuardAccess.grants
#print axioms guard_linked

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Wrapper
