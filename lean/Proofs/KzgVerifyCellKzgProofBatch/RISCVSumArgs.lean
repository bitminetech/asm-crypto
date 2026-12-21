import Proofs.KzgVerifyCellKzgProofBatch.RISCVSumFetch
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift add mov)
open Crypto.Poly1305.RISCV64 (Op execute observations)

def args (s : CPU) := execute (code .args) s
def dest (s : CPU) := s.mem.read64 (s.reg 2 + 48#64) + (s.reg 6 <<< 5)
def rightArg (s : CPU) := s.mem.read64 (s.reg 2 + 40#64) + (s.reg 25 <<< 5)



theorem args_effect (s : CPU) :
    let t := args s
    Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.pc = s.pc + 18#64 ∧ t.reg 10 = dest s ∧ t.reg 11 = rightArg s ∧
    t.reg 12 = s.reg 2 + 112#64 ∧ t.reg 25 = s.reg 25 ∧ t.reg 27 = dest s := by
  simp (config := {decide := true}) [args,Arrays.Keep,execute,dest,rightArg,code,add,mov,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Crypto.RISCV64.Width.load,
    CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

theorem args_trace (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations (code .args) s = observations (code .args) t := by
  simp (config := {decide := true}) [observations,code,add,mov,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc]
  exact sp

#print axioms args_effect
#print axioms args_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
