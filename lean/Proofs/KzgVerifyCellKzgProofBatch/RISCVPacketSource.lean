import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketCount

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift add li mov)
open Crypto.Poly1305.RISCV64 (Op execute observations)

open Crypto.BlsXmd.RISCV64 (add)

def firstArgs (s : CPU) := execute (code .first) s

theorem firstArgs_effect (s : CPU) :
    let t := firstArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 18#64 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 29 = s.reg 22 + 268416#64 ∧
    t.reg 30 = s.reg 26 + 8#64 ∧
    t.reg 7 = 18#64 := by
  simp (config := {decide := true}) [firstArgs,Arrays.Keep,code,execute,Op.step,ins,lift,add,li,mov,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]
  exact BitVec.add_comm _ _

theorem firstArgs_trace (s t : CPU) (pc : s.pc = t.pc) :
    observations (code .first) s = observations (code .first) t := by
  simp (config := {decide := true}) [code,observations,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,ins,lift,add,li,mov,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.put,CPU.advance,BitVec.add_assoc,pc]

#print axioms firstArgs_effect
#print axioms firstArgs_trace

def powerArgs (s : CPU) := execute (code .power) s

theorem powerArgs_effect (s : CPU) :
    let t := powerArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 20#64 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 29 = s.reg 9 + 1198080#64 ∧
    t.reg 30 = s.reg 26 + 152#64 ∧
    t.reg 7 = 36#64 := by
  simp (config := {decide := true}) [powerArgs,Arrays.Keep,code,execute,Op.step,ins,lift,add,li,mov,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]
  exact BitVec.add_comm _ _

theorem powerArgs_trace (s t : CPU) (pc : s.pc = t.pc) :
    observations (code .power) s = observations (code .power) t := by
  simp (config := {decide := true}) [code,observations,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,ins,lift,add,li,mov,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.put,CPU.advance,BitVec.add_assoc,pc]

#print axioms powerArgs_effect
#print axioms powerArgs_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
