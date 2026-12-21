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

theorem select_effect (s : CPU) :
    let t := run .select s
    (main t = main s ∧ t.reg 24 = s.reg 24 ∧ t.reg 8 = s.reg 8 ∧ t.reg 27 = s.reg 27) ∧ t.mem = s.mem ∧
    t.pc = s.pc + 26#64 ∧
    t.reg 19 = 1582080#64 ∧
    t.reg 14 = (s.reg 14 <<< 5) + 1572864#64 + s.reg 20 ∧
    t.reg 13 = s.reg 20 + 1582080#64 ∧ t.reg 15 = 32#64 := by
  simp (config := {decide := true}) [run,code,main,bank,execute,ins,lift,li,add,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

theorem select_trace (s t : CPU)
    (pc : s.pc = t.pc) :
    events .select s = events .select t := by
  simp (config := {decide := true}) [events,code,observations,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,ins,lift,add,li,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance,pc]

#print axioms select_effect
#print axioms select_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
