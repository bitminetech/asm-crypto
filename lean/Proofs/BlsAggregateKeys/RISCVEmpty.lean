import Proofs.BlsAggregateKeys.RISCVEntry
import Proofs.BlsAggregateKeys.RISCVTransferPath

namespace Crypto.BlsAggregateKeys.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 3600000

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)

theorem empty_bytes : emptyList = [scalar (.addi 10 0 9) 2,scalar (.jump (-32)) 2] := by decide +kernel

theorem empty_effect (s : CPU) :
    let t := execute emptyList s
    t.reg 10 = 9#64 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem ∧ t.pc = s.pc - 30#64 := by
  simp (config := {decide := true}) [empty_bytes,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc]
  bv_omega

theorem empty_grants (s : CPU) : DataGrants emptyList s := by
  rw [empty_bytes];exact ⟨rfl,rfl,trivial⟩

theorem empty_events (s : CPU) : observations emptyList s =
    [[.fetch s.pc 2],[.fetch (s.pc+2#64) 2]] := by rw [empty_bytes];rfl

theorem success_bytes : success = [scalar (.addi 10 0 0) 2] := by decide +kernel

theorem success_effect (s : CPU) :
    let t := execute success s
    t.reg 10 = 0#64 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem ∧ t.pc = s.pc + 2#64 := by
  simp (config := {decide := true}) [success_bytes,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.advance,CPU.put]

end Crypto.BlsAggregateKeys.RISCV64
