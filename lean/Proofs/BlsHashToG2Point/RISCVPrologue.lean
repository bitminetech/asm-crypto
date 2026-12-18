import Proofs.BlsHashToG2Point.RISCVRelease

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute lift_execute)

structure HeaderAccess (s : CPU) : Prop where
  length : (Access.write (s.reg 19#5) .double).permitted s.mem = true
  output : (Access.write (s.reg 19#5 + 8) .double).permitted s.mem = true
  msg : (Access.read (s.reg 10#5 + 16) .double).permitted s.mem = true
  dst : (Access.read (s.reg 11#5 + 16) .double).permitted s.mem = true
  scratch : (Access.write (s.reg 19#5 + 1704) .double).permitted s.mem = true

theorem header_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 32#64) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s)
    (data : DataGrants (header.map Op.core) s) :
    Replay base s (headerEvents s) (headerState s) := by
  have path := fragment_replay header_checked pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded (header.map Op.core) s = headerState s := by
    change execute (header.map Op.core) s = _
    rw [lift_execute,header_step]
  have trace : observations (header.map Op.core) s = headerEvents s := by
    rw [← header_events]
    rfl
  rw [exec,trace] at path
  exact path

#print axioms header_linked

end Crypto.BlsHashToG2Point.RISCV64.Wrapper
