import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterState

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors.Control
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.RISCV64 (Instruction Width Branch)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins lift br add)

theorem branch (s : CPU) :
    let t := run .test s
    FactorCall.Keep s t ∧ t.mem = s.mem ∧ t.reg 17 = index s ∧
    t.pc = s.pc + (if (index s).toNat < (s.reg 8).toNat then 6#64 else 232#64) := by
  simp (config := {decide := true}) [run,code,FactorCall.Keep,index,execute,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.load,CPU.reg,CPU.put,CPU.advance,Branch.taken,BitVec.ult,BitVec.add_assoc]
  all_goals split <;> simp_all

theorem advance (s : CPU) :
    let t := run .advance s
    FactorCall.Keep s t ∧ t.pc = s.pc + (-224#64) ∧
    t.mem = s.mem.write64 (s.reg 2) (index s + 1) := by
  simp (config := {decide := true}) [run,code,FactorCall.Keep,index,execute,add,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.load,Width.store,CPU.reg,CPU.put,CPU.advance,CPU.write,BitVec.add_assoc]

#print axioms branch
#print axioms advance
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors.Control
