import Proofs.KzgEvaluate.RISCVOperations

namespace Crypto.Kzg.Evaluate.RISCV64
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

theorem scanNext_effect (s : CPU) :
    let i := s.reg 23#5 + 1#64
    execute scanNext s =
      (((s.put 23 i).put 5 4096#64).advance 4).advance
        (if i < 4096#64 then (-68#64).toNat else 4) := by
  rw [scanNext_bytes]
  simp (config := {decide := true}) [scanNextOps,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.put,CPU.advance,BitVec.ult_eq_decide,BitVec.lt_def,BitVec.add_assoc]
  split <;> simp_all <;> split <;> first | rfl | omega

theorem next_effect (s : CPU) :
    let i := s.reg 23#5 + 1#64
    execute next s =
      (((s.put 23 i).put 5 4096#64).advance 4).advance
        (if i < 4096#64 then (-20#64).toNat else 4) := by
  rw [next_bytes]
  simp (config := {decide := true}) [nextOps,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.put,CPU.advance,BitVec.ult_eq_decide,BitVec.lt_def,BitVec.add_assoc]
  split <;> simp_all <;> split <;> first | rfl | omega

theorem advance_effect (s : CPU) :
    let i := s.reg 23#5 + 1#64
    execute advance s =
      (((s.put 23 i).put 5 4096#64).advance 4).advance
        (if i < 4096#64 then (-68#64).toNat else 4) := by
  rw [advance_bytes]
  simp (config := {decide := true}) [advanceOps,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.put,CPU.advance,BitVec.ult_eq_decide,BitVec.lt_def,BitVec.add_assoc]
  split <;> simp_all <;> split <;> first | rfl | omega

end Crypto.Kzg.Evaluate.RISCV64
