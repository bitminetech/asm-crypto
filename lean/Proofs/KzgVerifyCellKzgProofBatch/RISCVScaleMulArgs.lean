import Proofs.KzgVerifyCellKzgProofBatch.RISCVScalePowerArgs
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift add li mov)
open Crypto.Poly1305.RISCV64 (Op execute observations)

def mulArgs (s : CPU) := execute (code .mul) s
def powerAddr (s : CPU) := s.mem.read64 (s.reg 2 + 40#64) + (s.reg 25 <<< 5)
def resultAddr (s : CPU) := s.mem.read64 (s.reg 2 + 64#64) + (s.reg 25 <<< 5)

theorem mulArgs_effect (s : CPU) :
    let t := mulArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 14#64 ∧
    t.reg 10 = powerAddr s ∧
    t.reg 11 = s.reg 26 ∧
    t.reg 12 = resultAddr s ∧
    t.reg 25 = s.reg 25 ∧ t.reg 26 = s.reg 26 := by
  simp (config := {decide := true}) [mulArgs,Arrays.Keep,execute,powerAddr,resultAddr,code,ins,lift,mov,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Crypto.RISCV64.Width.load,
    CPU.advance,CPU.write,CPU.put,CPU.reg,BitVec.add_assoc]

theorem mulArgs_trace (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations (code .mul) s = observations (code .mul) t := by
  simp (config := {decide := true}) [observations,code,ins,lift,mov,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc]
  exact sp


#print axioms mulArgs_effect
#print axioms mulArgs_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
