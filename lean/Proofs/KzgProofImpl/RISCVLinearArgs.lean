import Proofs.KzgProofImpl.RISCVRewind
import Proofs.KzgProofImpl.Headers

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

theorem linearArgs_effect (s : CPU) :
    let u := execute linearArgs s
    u.reg 10#5 = s.reg 9#5 ∧
    u.reg 11#5 = s.reg 20#5 + 524288#64 ∧
    u.reg 12#5 = s.reg 20#5 + 655360#64 ∧
    u.reg 13#5 = s.reg 20#5 + 655368#64 ∧
    u.reg 14#5 = s.reg 21#5 ∧
    u.pc = s.pc + 52#64 ∧
    u.mem = (s.mem.write64 (s.reg 20#5 + 655360#64) 4096#64).write64 (s.reg 20#5 + 655368#64) 168232#64 ∧
    u.reg 2#5 = s.reg 2#5 ∧
    True ∧
    u.reg 9#5 = s.reg 9#5 ∧
    u.reg 18#5 = s.reg 18#5 ∧
    u.reg 19#5 = s.reg 19#5 ∧
    u.reg 20#5 = s.reg 20#5 ∧
    u.reg 21#5 = s.reg 21#5 ∧
    u.reg 22#5 = s.reg 22#5 ∧
    u.reg 23#5 = s.reg 23#5 := by
  rw [linearArgs_bytes]
  simp (config := {decide := true,maxSteps := 1000000}) [linearArgsOps,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.store,
    CPU.reg,CPU.put,CPU.write,CPU.advance,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.ProofImpl.RISCV64
