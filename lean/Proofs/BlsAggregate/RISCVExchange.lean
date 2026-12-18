import Proofs.BlsAggregate.RISCVStatus

namespace Crypto.BlsAggregate.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem exchange_bytes : exchange =
    [scalar (.add 5 0 21) 2, scalar (.add 21 0 22) 2, scalar (.add 22 0 5) 2] := by decide +kernel

theorem exchange_effect (s : CPU) :
    let t := execute exchange s
    t.reg 18 = s.reg 18 ∧ t.reg 19 = s.reg 19 ∧ t.reg 20 = s.reg 20 ∧
    t.reg 21 = s.reg 22 ∧ t.reg 22 = s.reg 21 ∧ t.reg 2 = s.reg 2 ∧
    t.mem = s.mem ∧ t.pc = s.pc + 6#64 := by
  simp (config := {decide := true}) [exchange_bytes,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc]

theorem exchange_grants (s : CPU) : DataGrants exchange s := by
  rw [exchange_bytes];exact ⟨rfl,rfl,rfl,trivial⟩

theorem exchange_events (s : CPU) : observations exchange s =
    [[.fetch s.pc 2],[.fetch (s.pc+2#64) 2],[.fetch (s.pc+4#64) 2]] := by
  rw [exchange_bytes]
  rw [show s.pc + 4#64 = s.pc + 2#64 + 2#64 by rw [BitVec.add_assoc];rfl]
  rfl

#print axioms exchange_bytes
#print axioms exchange_effect
#print axioms exchange_grants
#print axioms exchange_events

end Crypto.BlsAggregate.RISCV64
