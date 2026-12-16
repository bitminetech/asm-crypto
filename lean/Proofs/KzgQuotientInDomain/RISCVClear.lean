import Proofs.KzgQuotientInDomain.RISCVOperations
import Proofs.KzgBatchInverse.RISCVStep

namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.HMACSHA256.ARM64 (writeWords)

theorem start_effect (s : CPU) :
    execute start s = (s.put 24#5 0).advance 2 := by
  rw [start_bytes]
  simp (config := {decide := true}) [startOps,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.reg,CPU.put,CPU.advance]

theorem clear_effect (s : CPU) :
    execute clear s = {(s.put 24#5 0) with pc := s.pc + 18#64, mem := writeWords s.mem (s.reg 9#5) (fun _ => 0) 4} := by
  rw [clear_bytes]
  simp (config := {decide := true}) [clearOps,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.advance,CPU.put,CPU.write,Crypto.RISCV64.Width.store,writeWords,BitVec.add_assoc]

end Crypto.Kzg.QuotientInDomain.RISCV64
