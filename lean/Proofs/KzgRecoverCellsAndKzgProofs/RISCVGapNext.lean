import Proofs.KzgRecoverCellsAndKzgProofs.RISCVGapInit

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.RISCV64 (Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins lift li add br)

theorem advance_effect (s : CPU) :
    let t := move .next s
    Stable s t ∧ t.mem = s.mem ∧ t.reg 8 = s.reg 8 ∧
    t.reg 13 = s.reg 13 + 1 ∧
    t.pc = s.pc + (if (s.reg 13 + 1).toNat < 128 then (-36#64) else 10#64) := by
  simp (config := {decide := true}) [move,Stable,bank,execute,code,br,add,li,ins,lift,Op.step,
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
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
