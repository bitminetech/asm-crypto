import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketLaunch

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift add li mov)
open Crypto.Poly1305.RISCV64 (Op execute observations)

open Crypto.BlsXmd.RISCV64 (add)

def count (s : CPU) := execute (code .count) s

theorem count_effect (s : CPU) :
    let t := count s
    Arrays.Keep s t ∧ t.pc = s.pc + 18#64 ∧
    t.reg 26 = s.reg 22 + 268992#64 ∧
    t.mem = s.mem.write64 (s.reg 22 + 268992#64) 2#64 := by
  simp (config := {decide := true}) [count,Arrays.Keep,code,
    execute,Op.step,ins,lift,li,add,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.reg,CPU.put,CPU.advance,
    CPU.write,Crypto.RISCV64.Width.store,BitVec.add_assoc]

theorem count_trace (s t : CPU) (pc : s.pc = t.pc) (work : s.reg 22 = t.reg 22) :
    observations (code .count) s = observations (code .count) t := by
  simp (config := {decide := true}) [CPU.reg] at work
  simp (config := {decide := true}) [code,observations,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,ins,lift,li,add,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.reg,CPU.put,CPU.advance,
    BitVec.add_assoc,pc,work]

#print axioms count_effect
#print axioms count_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
