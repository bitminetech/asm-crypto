import Proofs.BlsFastAggregateVerifyCached.RISCVHit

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

theorem hit_checked : checkFragment 254 (hitGate.map Op.core) = true := by
  decide +kernel

structure HitAccess (s : CPU) : Prop where
  offset : (Access.read (s.reg 26) .double).permitted s.mem = true

theorem HitAccess.grants {s : CPU} (h : HitAccess s) : DataGrants (hitGate.map Op.core) s := by
  apply data_from_rows
  have trace : observations (hitGate.map Op.core) s = hitLog s := by
    rw [← hit_events]
    rfl
  intro row here a hit
  rw [trace] at here
  simp only [hitLog,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl | rfl <;>
    simp only [List.drop_succ_cons,List.drop_zero,List.mem_singleton,List.not_mem_nil] at hit
  all_goals subst a
  · exact h.offset

theorem hit_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 254#64) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s)
    (data : DataGrants (hitGate.map Op.core) s) :
    Replay base s (hitLog s) (onHit s) := by
  have path := fragment_replay hit_checked pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded (hitGate.map Op.core) s = onHit s := by
    change execute (hitGate.map Op.core) s = _
    rw [lift_execute,hit_effect]
  have trace : observations (hitGate.map Op.core) s = hitLog s := by
    rw [← hit_events]
    rfl
  rw [exec,trace] at path
  exact path

#print axioms hit_checked
#print axioms HitAccess.grants
#print axioms hit_linked

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Wrapper
