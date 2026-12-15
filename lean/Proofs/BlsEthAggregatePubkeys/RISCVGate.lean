import Proofs.X25519Invert.RISCV64SailRetire
import Proofs.BlsEthAggregatePubkeys.RISCVFrame
import Proofs.RISCV64.Generated.SailBlsEthAggregatePubkeysDecode

namespace Crypto.BlsEthAggregatePubkeys.RISCV64
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op valid execute scalar)

theorem gate_bytes : gate = [scalar (.branch .ne 10 0 12) 2] := by decide +kernel

theorem wrapper_valid :
    (Crypto.BlsEthAggregatePubkeys.Image.riscvInstructions.all
      fun c => (Crypto.P256.PointMul.RISCV64.decodeChunk c).any valid) = true := by decide +kernel

structure Branch (s t : CPU) : Prop where
  pc : t.pc = s.pc + if s.reg 10 = 0#64 then 2#64 else 12#64
  regs : t.regs = s.regs
  mem : t.mem = s.mem

theorem branch (s : CPU) : Branch s (execute gate s) := by
  by_cases h : s.regs[10] = 0#64
  all_goals constructor
  all_goals simp (config := {decide := true}) [gate_bytes,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,h,BitVec.add_assoc]

end Crypto.BlsEthAggregatePubkeys.RISCV64
