import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateProduct
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute observations)

def total (s : CPU) := execute (code .total) s
def sumArg (s : CPU) := s.reg 26 + (s.reg 27 <<< 5)
def tempArg (s : CPU) := s.reg 2 + 144#64

theorem total_effect (s : CPU) :
    let t := total s
    Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.pc = s.pc + 12#64 ∧ t.reg 10 = sumArg s ∧ t.reg 11 = tempArg s ∧
    t.reg 12 = s.reg 2 + 112#64 ∧ t.reg 27 = s.reg 27 ∧ t.reg 25 = s.reg 25 ∧ t.reg 26 = s.reg 26 := by
  simp (config := {decide := true}) [total,Arrays.Keep,execute,sumArg,tempArg,code,add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

theorem total_trace (s t : CPU) (pc : s.pc = t.pc) :
    observations (code .total) s = observations (code .total) t := by
  simp (config := {decide := true}) [observations,code,add,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc]

#print axioms total_effect
#print axioms total_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
