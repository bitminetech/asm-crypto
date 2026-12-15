import Proofs.KzgBatchInverse.RISCVCapture
namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

theorem gate_bytes :
    gate = [scalar (.branch .geu 20 19 100) 4] ∧
    backGate = [scalar (.branch .eq 20 0 128) 4] := by decide +kernel

theorem end_effect (s : CPU) :
    execute gate s = s.advance (if s.reg 20#5 < s.reg 19#5 then 4 else 100) := by
  rw [gate_bytes.1]
  simp (config := {decide := true}) [execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,BitVec.ult_eq_decide,BitVec.lt_def]
  split <;> simp_all <;> split <;> first | rfl | omega

theorem back_effect (s : CPU) :
    execute backGate s = s.advance (if s.reg 20#5 = 0#64 then 128 else 4) := by
  rw [gate_bytes.2]
  simp (config := {decide := true}) [execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg]
  split <;> rfl

end Crypto.Kzg.BatchInverse.RISCV64
