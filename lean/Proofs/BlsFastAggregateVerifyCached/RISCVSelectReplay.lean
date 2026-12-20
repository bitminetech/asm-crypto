import Proofs.BlsFastAggregateVerifyCached.RISCVHeaderReplay
import Proofs.BlsFastAggregateVerifyCached.RISCVSelect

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

theorem choose_checked : checkFragment 44 (choose.map Op.core) = true := by
  decide +kernel

structure ChooseAccess (s : CPU) : Prop where
  output : (Access.write (s.reg 16) .double).permitted s.mem = true
  offset : (Access.read (s.reg 11 + 8) .double).permitted s.mem = true
  count : (Access.read (s.reg 11 + 16) .double).permitted s.mem = true

theorem ChooseAccess.grants {s : CPU} (h : ChooseAccess s) : DataGrants (choose.map Op.core) s := by
  apply data_from_rows
  have trace : observations (choose.map Op.core) s = chooseLog s := by
    rw [← choose_events]
    rfl
  intro row here a hit
  rw [trace] at here
  simp only [chooseLog,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.drop_succ_cons,List.drop_zero,List.mem_singleton,List.not_mem_nil] at hit
  all_goals subst a
  · exact h.output
  · exact h.offset
  · exact h.count

theorem choose_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 44#64) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s)
    (data : DataGrants (choose.map Op.core) s) :
    Replay base s (chooseLog s) (chosen s) := by
  have path := fragment_replay choose_checked pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded (choose.map Op.core) s = chosen s := by
    change execute (choose.map Op.core) s = _
    rw [lift_execute,choose_effect]
  have trace : observations (choose.map Op.core) s = chooseLog s := by
    rw [← choose_events]
    rfl
  rw [exec,trace] at path
  exact path

#print axioms choose_checked
#print axioms ChooseAccess.grants
#print axioms choose_linked

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Wrapper
