import Proofs.KzgVerifyBlobKzgProof.RISCVGate
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute lift_execute)

open Crypto.KzgVerifyBlobKzgProof.Image

theorem first_checked : checkFragment 40 (firstOps.map Op.core) = true := by
  decide +kernel

theorem first_grants {s : CPU} (h : (Access.read (s.reg 21) .double).permitted s.mem = true) : DataGrants (firstOps.map Op.core) s := by
  apply data_from_rows
  have trace : observations (firstOps.map Op.core) s = firstLog s := by
    rw [← first_events]
    rfl
  intro row here a hit
  rw [trace] at here
  simp only [firstLog,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl | rfl <;>
    simp only [List.drop_succ_cons,List.drop_zero,List.mem_singleton,List.not_mem_nil] at hit
  all_goals subst a
  exact h

theorem first_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 40#64) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s)
    (data : DataGrants (firstOps.map Op.core) s) :
    Replay base s (firstLog s) (firstTest s) := by
  have path := fragment_replay first_checked pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded (firstOps.map Op.core) s = firstTest s := by
    change execute (firstOps.map Op.core) s = _
    rw [lift_execute,first_effect]
  have trace : observations (firstOps.map Op.core) s = firstLog s := by
    rw [← first_events]
    rfl
  rw [exec,trace] at path
  exact path

#print axioms first_checked
#print axioms first_grants
#print axioms first_linked

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Wrapper
