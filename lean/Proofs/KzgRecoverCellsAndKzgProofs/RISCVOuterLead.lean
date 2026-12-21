import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterReverse

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.RISCV64 (Instruction Width)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins lift li add)

theorem lead_effect (s : CPU) :
    let t := run .lead s
    (main t = main s ∧ t.reg 24 = s.reg 24 ∧ t.reg 8 = s.reg 8 ∧ t.reg 27 = s.reg 27) ∧ t.mem = s.mem ∧
    t.pc = s.pc + 18#64 ∧
    t.reg 19 = s.reg 19 ∧
    t.reg 14 = s.reg 24 + (index s <<< 5) ∧
    t.reg 13 = t.reg 14 + 32#64 ∧ t.reg 15 = 32#64 := by
  simp (config := {decide := true}) [run,code,main,bank,execute,ins,lift,li,add,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.reg,CPU.put,CPU.advance,Width.load,index,BitVec.add_assoc]

theorem lead_trace (s t : CPU)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    events .lead s = events .lead t := by
  simp [CPU.reg] at sp
  simp (config := {decide := true}) [events,code,observations,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,ins,lift,add,li,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance,pc,Width.load,sp]

#print axioms lead_effect
#print axioms lead_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
