import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketSource

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift add li mov)
open Crypto.Poly1305.RISCV64 (Op execute observations)

open Crypto.BlsXmd.RISCV64 (add)

def flipArgs (s : CPU) := execute (code .flip) s

theorem flipArgs_effect (s : CPU) :
    let t := flipArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 16#64 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 10 = s.reg 22 + 268704#64 ∧
    t.reg 11 = s.reg 26 + 584#64 := by
  simp (config := {decide := true}) [flipArgs,Arrays.Keep,code,execute,Op.step,ins,lift,add,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

theorem flipArgs_trace (s t : CPU) (pc : s.pc = t.pc) :
    observations (code .flip) s = observations (code .flip) t := by
  simp (config := {decide := true}) [code,observations,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,ins,lift,add,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.put,CPU.advance,BitVec.add_assoc,pc]

#print axioms flipArgs_effect
#print axioms flipArgs_trace

def subtractArgs (s : CPU) := execute (code .subtract) s

theorem subtractArgs_effect (s : CPU) :
    let t := subtractArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 20#64 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 10 = s.reg 22 + 268560#64 ∧
    t.reg 11 = s.reg 26 + 584#64 ∧
    t.reg 12 = s.reg 26 + 728#64 := by
  simp (config := {decide := true}) [subtractArgs,Arrays.Keep,code,execute,Op.step,ins,lift,add,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

theorem subtractArgs_trace (s t : CPU) (pc : s.pc = t.pc) :
    observations (code .subtract) s = observations (code .subtract) t := by
  simp (config := {decide := true}) [code,observations,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,ins,lift,add,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.put,CPU.advance,BitVec.add_assoc,pc]

#print axioms subtractArgs_effect
#print axioms subtractArgs_trace

def sumArgs (s : CPU) := execute (code .sum) s

theorem sumArgs_effect (s : CPU) :
    let t := sumArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 20#64 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 10 = s.reg 26 + 728#64 ∧
    t.reg 11 = s.reg 22 + 268848#64 ∧
    t.reg 12 = s.reg 26 + 440#64 := by
  simp (config := {decide := true}) [sumArgs,Arrays.Keep,code,execute,Op.step,ins,lift,add,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

theorem sumArgs_trace (s t : CPU) (pc : s.pc = t.pc) :
    observations (code .sum) s = observations (code .sum) t := by
  simp (config := {decide := true}) [code,observations,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,ins,lift,add,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.put,CPU.advance,BitVec.add_assoc,pc]

#print axioms sumArgs_effect
#print axioms sumArgs_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
