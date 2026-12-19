import Proofs.BlsEthFastAggregateVerify.RISCVHeaderReplay
import Proofs.BlsEthFastAggregateVerify.RISCVCount
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsEthFastAggregateVerify.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute lift_execute)

open Crypto.BlsEthFastAggregateVerify.Image

theorem count_checked : checkFragment 44 (countOps.map Op.core) = true := by
  decide +kernel

#print axioms count_checked

theorem count_grants {s : CPU} (h : (Access.read (s.reg 10+16) .double).permitted s.mem = true) : DataGrants (countOps.map Op.core) s := by
  apply data_from_rows
  have trace : observations (countOps.map Op.core) s = countLog s := by
    rw [← count_events]
    rfl
  intro row here a hit
  rw [trace] at here
  simp only [countLog,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl <;>
    simp only [List.drop_succ_cons,List.drop_zero,List.mem_singleton,List.not_mem_nil] at hit
  all_goals subst a
  exact h

theorem count_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 44#64) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s)
    (data : DataGrants (countOps.map Op.core) s) :
    Replay base s (countLog s) (inspected s) := by
  have path := fragment_replay count_checked pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded (countOps.map Op.core) s = inspected s := by
    change execute (countOps.map Op.core) s = _
    rw [lift_execute,count_effect]
  have trace : observations (countOps.map Op.core) s = countLog s := by
    rw [← count_events]
    rfl
  rw [exec,trace] at path
  exact path

#print axioms count_grants
#print axioms count_linked

end Crypto.BlsEthFastAggregateVerify.RISCV64.Wrapper
