import Proofs.KzgRecoverCellsAndKzgProofs.RISCVGapSearch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.RISCV64 (Instruction)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (li ins lift)
theorem init (s : CPU) :
    let t := move .init s
    bank t = bank s ∧ t.mem = s.mem ∧ t.reg 23 = s.reg 23 ∧ t.reg 26 = s.reg 26 ∧ t.reg 27 = s.reg 20 + 1581056#64 ∧
    t.reg 13 = 0 ∧ t.reg 8 = 0 ∧ t.pc = s.pc + 10#64 := by
  simp (config := {decide := true}) [bank,move,code,execute,li,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]
  exact BitVec.add_comm _ _

theorem reset (s : CPU) :
    let t := move .reset s
    Keep s t ∧ t.reg 14 = 0 ∧ t.pc = s.pc + 2#64 := by
  simp (config := {decide := true}) [Keep,Stable,bank,move,code,execute,li,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance]

theorem start_trace (s t : CPU)
    (pc : s.pc = t.pc) :
    blockLog .init s = blockLog .init t ∧ blockLog .reset s = blockLog .reset t := by
  simp (config := {decide := true}) [blockLog,code,pc,observations,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,li,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance]

#print axioms init
#print axioms reset
#print axioms start_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
