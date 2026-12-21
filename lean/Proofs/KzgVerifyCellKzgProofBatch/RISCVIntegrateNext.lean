import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateStore

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate

open Crypto.RISCV64 (CPU Reg Instruction Width Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift add)
open Crypto.AES128CTR.RISCV64 (decodeChunk)

open Crypto.BlsXmd.RISCV64 (li)
def advance (s : CPU) := execute (code .next) s

theorem advance_effect (s : CPU) :
    let t := advance s
    Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.reg 25 = s.reg 25 ∧ t.reg 26 = s.reg 26 ∧
    t.reg 27 = s.reg 27 + 1 ∧
    t.pc = s.pc + (if (s.reg 27 + 1).toNat < 64 then (-62#64) else 10#64) := by
  simp (config := {decide := true}) [advance,Arrays.Keep,execute,code,br,add,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Branch.taken,BitVec.ult,CPU.advance,CPU.write,CPU.reg,CPU.put,BitVec.add_assoc]
  split <;> simp_all

theorem advance_trace (s t : CPU) (pc : s.pc = t.pc) :
    observations (code .next) s = observations (code .next) t := by
  simp (config := {decide := true}) [observations,code,br,add,li,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,pc]

#print axioms advance_effect
#print axioms advance_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
