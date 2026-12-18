import Proofs.BlsAggregate.RISCVCapture

namespace Crypto.BlsAggregate.RISCV64
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem gate_bytes : gate = [scalar (.branch .ne 10 0 44) 2] := by decide +kernel

structure Branch (s t : CPU) : Prop where
  pc : t.pc = s.pc + if s.reg 10 = 0#64 then 2#64 else 44#64
  regs : t.regs = s.regs
  mem : t.mem = s.mem

theorem branch (s : CPU) : Branch s (execute gate s) := by
  by_cases h : s.regs[10] = 0#64
  all_goals constructor
  all_goals simp (config := {decide := true}) [gate_bytes,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,h]

#print axioms gate_bytes
#print axioms branch

end Crypto.BlsAggregate.RISCV64
