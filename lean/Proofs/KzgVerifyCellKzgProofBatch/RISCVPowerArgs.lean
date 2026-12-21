import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerBegin
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift add)
open Crypto.Poly1305.RISCV64 (Op execute observations)

def args (s : CPU) := execute (code .args) s
def output (s : CPU) := (s.reg 25 <<< 5) + s.reg 26

theorem args_effect (s : CPU) :
    let t := args s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 18#64 ∧
    t.reg 10 = output s - 32#64 ∧ t.reg 11 = s.reg 22 + 262144#64 ∧
    t.reg 12 = output s ∧ t.reg 25 = s.reg 25 ∧ t.reg 26 = s.reg 26 := by
  simp (config := {decide := true}) [args,output,Arrays.Keep,execute,code,add,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc,BitVec.sub_eq_add_neg]

theorem args_trace (s t : CPU) (pc : s.pc = t.pc) :
    observations (code .args) s = observations (code .args) t := by
  simp (config := {decide := true}) [observations,code,add,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc]

#print axioms args_effect
#print axioms args_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
