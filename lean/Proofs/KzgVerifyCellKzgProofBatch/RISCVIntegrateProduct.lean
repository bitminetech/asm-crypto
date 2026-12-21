import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateComplete
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute observations)

def product (s : CPU) := execute (code .product) s
def coefficient (s : CPU) := s.mem.read64 (s.reg 2 + 104#64) + (s.reg 27 <<< 5)
def powerArg (s : CPU) := s.mem.read64 (s.reg 2 + 40#64) + (s.reg 25 <<< 5)

theorem product_effect (s : CPU) :
    let t := product s
    Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.pc = s.pc + 18#64 ∧ t.reg 10 = coefficient s ∧ t.reg 11 = powerArg s ∧
    t.reg 12 = s.reg 2 + 144#64 ∧ t.reg 27 = s.reg 27 ∧ t.reg 25 = s.reg 25 ∧ t.reg 26 = s.reg 26 := by
  simp (config := {decide := true}) [product,Arrays.Keep,execute,coefficient,powerArg,code,add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Crypto.RISCV64.Width.load,
    CPU.advance,CPU.write,CPU.put,CPU.reg,BitVec.add_assoc]

theorem product_trace (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations (code .product) s = observations (code .product) t := by
  simp (config := {decide := true}) [observations,code,add,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc]
  exact sp

#print axioms product_effect
#print axioms product_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
