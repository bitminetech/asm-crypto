import Proofs.KzgBatchInverse.RISCVCopy

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.HMACSHA256.ARM64 (writeWords)
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000

theorem step_bytes :
    forwardStep = [scalar (.addi 20 20 1) 2,scalar (.jump (-98)) 2] ∧
    backJump = [scalar (.jump (-126)) 2] ∧
    skipZero = [scalar (.store .double 0 22 0) 4, scalar (.store .double 0 22 8) 4,
      scalar (.store .double 0 22 16) 4,scalar (.store .double 0 22 24) 4,
      scalar (.jump (-64)) 2] := by decide +kernel

theorem step_effect (s : CPU) :
    execute forwardStep s = {(s.put 20#5 (s.reg 20#5 + 1#64)) with pc := s.pc - 96#64} ∧
    execute backJump s = {s with pc := s.pc - 126#64} ∧
    execute skipZero s = {s with pc := s.pc - 48#64, mem := writeWords s.mem (s.reg 22#5) (fun _ => 0) 4} := by
  rw [step_bytes.1,step_bytes.2.1,step_bytes.2.2]
  simp (config := {decide := true}) [execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.advance,CPU.put,CPU.write,Crypto.RISCV64.Width.store,
    writeWords,BitVec.add_assoc,BitVec.sub_eq_add_neg]

end Crypto.Kzg.BatchInverse.RISCV64
