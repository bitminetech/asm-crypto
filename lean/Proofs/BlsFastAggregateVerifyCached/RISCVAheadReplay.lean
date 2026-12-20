import Proofs.BlsFastAggregateVerifyCached.RISCVAhead
import Proofs.BlsFastAggregateVerifyCached.RISCVGuardReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsCoreVerifyPoint.RISCV64 (scalar)
open Crypto.BlsFastAggregateVerifyCached.Image

def addressLog (s : CPU) : List (List Access) :=
  [[.fetch s.pc 4,.read (s.reg 19#5+8#64) .double],[.fetch (s.pc+4) 4],
   [.fetch (s.pc+8) 2],[.fetch (s.pc+10) 4],[.fetch (s.pc+14) 4],
   [.fetch (s.pc+18) 4,.read (s.reg 19#5+16#64) .double],
   [.fetch (s.pc+22) 2],[.fetch (s.pc+24) 2]]

theorem address_events (s : CPU) : observations addresses s = addressLog s := by
  simp (config := {decide := true}) [observations,addresses,addressLog,scalar,Op.accesses,
    Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,CPU.put,CPU.reg,CPU.advance,BitVec.add_assoc]

theorem address_linked {base : Addr} (s : CPU) (pc : s.pc = base+180#64)
    (image : CodeLoadedAt base s) (code : CodeGrants riscvInstructions base s)
    (stride : (Access.read (s.reg 19#5+8#64) .double).permitted s.mem = true)
    (offset : (Access.read (s.reg 19#5+16#64) .double).permitted s.mem = true) :
    Replay base s (addressLog s) (execute addresses s) := by
  have g : DataGrants addresses s := by
    apply data_from_rows
    intro row here a hit
    rw [address_events] at here
    simp only [addressLog,List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.drop_succ_cons,List.drop_zero,List.mem_singleton,List.not_mem_nil] at hit
    all_goals subst a
    · exact stride
    · exact offset
  rw [← address_events]
  exact fragment_replay addresses_checked pc image code g

#print axioms address_events
#print axioms address_linked

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Wrapper
