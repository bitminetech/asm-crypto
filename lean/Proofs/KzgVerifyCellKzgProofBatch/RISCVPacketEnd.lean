import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketPoints

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift add li mov)
open Crypto.Poly1305.RISCV64 (Op execute observations)

open Crypto.BlsXmd.RISCV64 (add)

def twistArgs (s : CPU) := execute (code .twist) s

theorem twistArgs_effect (s : CPU) :
    let t := twistArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 12#64 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 10 = s.reg 9 + 1179648#64 ∧
    t.reg 11 = s.reg 26 + 584#64 := by
  simp (config := {decide := true}) [twistArgs,Arrays.Keep,code,execute,Op.step,ins,lift,add,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

theorem twistArgs_trace (s t : CPU) (pc : s.pc = t.pc) :
    observations (code .twist) s = observations (code .twist) t := by
  simp (config := {decide := true}) [code,observations,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,ins,lift,add,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.put,CPU.advance,BitVec.add_assoc,pc]

#print axioms twistArgs_effect
#print axioms twistArgs_trace

def checkArgs (s : CPU) := execute (code .check) s

theorem checkArgs_effect (s : CPU) :
    let t := checkArgs s
    t.reg 2 = s.reg 2 + 176#64 ∧ t.mem = s.mem ∧ t.pc = s.pc + 18#64 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 10 = s.reg 26 ∧
    t.reg 11 = s.reg 22 + 269864#64 ∧
    t.reg 12 = s.reg 23 := by
  simp (config := {decide := true}) [checkArgs,code,execute,Op.step,ins,lift,add,mov,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

theorem checkArgs_trace (s t : CPU) (pc : s.pc = t.pc) :
    observations (code .check) s = observations (code .check) t := by
  simp (config := {decide := true}) [code,observations,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,ins,lift,add,mov,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.put,CPU.advance,BitVec.add_assoc,pc]

#print axioms checkArgs_effect
#print axioms checkArgs_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
