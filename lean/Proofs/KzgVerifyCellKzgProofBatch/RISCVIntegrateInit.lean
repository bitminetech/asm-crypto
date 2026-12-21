import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateTotal
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute observations)

def init (s : CPU) := execute (code .init) s

theorem init_effect (s : CPU) :
    Arrays.Keep s (init s) ∧ (init s).mem = s.mem ∧ (init s).pc = s.pc + 2#64 ∧
    (init s).reg 27 = 0 ∧ (init s).reg 25 = s.reg 25 ∧ (init s).reg 26 = s.reg 26 := by
  simp (config := {decide := true}) [init,code,execute,ins,lift,li,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.write,CPU.advance,Arrays.Keep]

theorem init_trace (s t : CPU) (pc : s.pc = t.pc) :
    observations (code .init) s = observations (code .init) t := by
  simp (config := {decide := true}) [observations,code,ins,lift,li,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,pc]

#print axioms init_effect
#print axioms init_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
