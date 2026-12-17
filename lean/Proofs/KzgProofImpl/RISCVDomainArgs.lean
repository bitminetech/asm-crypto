import Proofs.KzgProofImpl.RISCVRewind
import Proofs.KzgProofImpl.Headers

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

theorem domainArgs_effect (s : CPU) :
    let u := execute domainArgs s
    u.reg 10#5 = s.reg 20#5 ∧
    u.pc = s.pc + 2#64 ∧
    u.mem = s.mem ∧
    u.reg 2#5 = s.reg 2#5 ∧
    True ∧
    u.reg 9#5 = s.reg 9#5 ∧
    u.reg 18#5 = s.reg 18#5 ∧
    u.reg 19#5 = s.reg 19#5 ∧
    u.reg 20#5 = s.reg 20#5 ∧
    u.reg 21#5 = s.reg 21#5 ∧
    u.reg 22#5 = s.reg 22#5 ∧
    u.reg 23#5 = s.reg 23#5 := by
  rw [domainArgs_bytes]
  simp (config := {decide := true,maxSteps := 1000000}) [domainArgsOps,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.store,
    CPU.reg,CPU.put,CPU.write,CPU.advance,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.ProofImpl.RISCV64
