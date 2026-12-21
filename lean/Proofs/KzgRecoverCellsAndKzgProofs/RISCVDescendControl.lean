import Proofs.KzgRecoverCellsAndKzgProofs.RISCVDescendOps

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Descending.Control

open Crypto.RISCV64 (CPU Reg Instruction Width Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift add)
open Crypto.AES128CTR.RISCV64 (decodeChunk)

theorem branch (s : CPU) :
    execute (code .test) s = {s with pc := s.pc +
      if (s.reg 25) = 0#64 then 68#64 else 4#64} := by
  simp (config := {decide := true}) [execute,code,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Branch.taken,CPU.advance,CPU.reg]
  all_goals split <;> simp_all

theorem advance (s : CPU) :
    execute (code .back) s = {s.put 25 (s.reg 25 - 1) with pc := s.pc + (-64#64)} := by
  simp (config := {decide := true}) [execute,code,
    add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,BitVec.add_assoc,CPU.advance,CPU.put,CPU.reg,BitVec.sub_eq_add_neg]

theorem same_trace (s t : CPU) (pc : s.pc = t.pc) :
    observations (code .test) s = observations (code .test) t ∧
    observations (code .back) s = observations (code .back) t := by
  simp (config := {decide := true}) [observations,code,add,br,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,pc]

#print axioms branch
#print axioms advance
#print axioms same_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Descending.Control
