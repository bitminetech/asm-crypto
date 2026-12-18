import Proofs.BlsAggregate.RISCVCapture
import Proofs.BlsAggregate.RISCVFragments

namespace Crypto.BlsAggregate.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 3600000

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem empty_bytes : emptyList = [scalar (.addi 10 0 9) 2,scalar (.jump 4) 2] := by decide +kernel

theorem empty_effect (s : CPU) :
    let t := execute emptyList s
    t.reg 10 = 9#64 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem ∧ t.pc = s.pc + 6#64 := by
  simp (config := {decide := true}) [empty_bytes,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc]

theorem empty_grants (s : CPU) : DataGrants emptyList s := by
  rw [empty_bytes];exact ⟨rfl,rfl,trivial⟩

theorem empty_events (s : CPU) : observations emptyList s =
    [[.fetch s.pc 2],[.fetch (s.pc+2#64) 2]] := by rw [empty_bytes];rfl

theorem success_bytes : success = [scalar (.addi 10 0 0) 2,scalar (.jump 8) 2] := by decide +kernel

theorem success_effect (s : CPU) :
    let t := execute success s
    t.reg 10 = 0#64 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem ∧ t.pc = s.pc + 10#64 := by
  simp (config := {decide := true}) [success_bytes,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc]

theorem success_grants (s : CPU) : DataGrants success s := by
  rw [success_bytes];exact ⟨rfl,rfl,trivial⟩

theorem success_events (s : CPU) : observations success s =
    [[.fetch s.pc 2],[.fetch (s.pc+2#64) 2]] := by rw [success_bytes];rfl

theorem invalid_bytes : invalidSignature = [scalar (.addi 10 0 8) 2] := by decide +kernel

theorem invalid_effect (s : CPU) :
    let t := execute invalidSignature s
    t.reg 10 = 8#64 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem ∧ t.pc = s.pc + 2#64 := by
  simp (config := {decide := true}) [invalid_bytes,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.advance,CPU.put]

theorem invalid_grants (s : CPU) : DataGrants invalidSignature s := by
  rw [invalid_bytes];exact ⟨rfl,trivial⟩

theorem invalid_events (s : CPU) : observations invalidSignature s =
    [[.fetch s.pc 2]] := by rw [invalid_bytes];rfl

#print axioms empty_bytes
#print axioms empty_effect
#print axioms empty_grants
#print axioms empty_events
#print axioms success_bytes
#print axioms success_effect
#print axioms success_grants
#print axioms success_events
#print axioms invalid_bytes
#print axioms invalid_effect
#print axioms invalid_grants
#print axioms invalid_events

end Crypto.BlsAggregate.RISCV64
