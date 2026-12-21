import Proofs.KzgVerifyCellKzgProofBatch.ScaleExponent
import Proofs.KzgVerifyCellKzgProofBatch.RISCVScaleCursor
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute observations)

open Crypto.BlsXmd.RISCV64 (add)
def init (s : CPU) := execute (code .init) s

theorem init_effect (s : CPU) :
    Arrays.Keep s (init s) ∧ (init s).pc = s.pc + 34#64 ∧
    (init s).reg 25 = 0 ∧ (init s).reg 26 = s.reg 22 + 262176#64 ∧
    (init s).mem = Scaling.init s.mem (s.reg 22 + 262208#64) := by
  simp (config := {decide := true}) [init,Arrays.Keep,code,Scaling.init,Crypto.HMACSHA256.ARM64.writeWords,
    execute,Op.step,ins,lift,li,add,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.reg,CPU.put,CPU.advance,
    CPU.write,Crypto.RISCV64.Width.store,BitVec.add_assoc]

theorem init_trace (s t : CPU) (pc : s.pc = t.pc) (work : s.reg 22 = t.reg 22) :
    observations (code .init) s = observations (code .init) t := by
  simp (config := {decide := true}) [CPU.reg] at work
  simp (config := {decide := true}) [code,observations,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,ins,lift,li,add,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.reg,CPU.put,CPU.advance,
    CPU.write,BitVec.add_assoc,pc,work]

#print axioms init_effect
#print axioms init_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
