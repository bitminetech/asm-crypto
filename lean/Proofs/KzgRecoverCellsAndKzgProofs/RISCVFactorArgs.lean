import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFactorOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.FactorCall
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins lift mov add)

def Keep (s t : CPU) :=
  t.reg 2 = s.reg 2 ∧
  t.reg 9 = s.reg 9 ∧
  t.reg 18 = s.reg 18 ∧
  t.reg 19 = s.reg 19 ∧
  t.reg 20 = s.reg 20 ∧
  t.reg 21 = s.reg 21 ∧
  t.reg 22 = s.reg 22 ∧
  t.reg 23 = s.reg 23 ∧
  t.reg 24 = s.reg 24 ∧
  t.reg 25 = s.reg 25 ∧
  t.reg 26 = s.reg 26 ∧
  t.reg 27 = s.reg 27 ∧
  t.reg 8 = s.reg 8

def args (_c : Context) (b : Step) (s : CPU) := execute (code b) s

theorem setup (c : Context) (b : Step) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b)) :
    let t := args c b s
    Keep s t ∧ t.mem = s.mem ∧ t.pc = c.base + BitVec.ofNat 64 (call b).1 ∧
    t.reg 10 = (match b with
      | .mul => s.reg 24 + (s.reg 25 <<< 5) | .sub => s.reg 24 + (s.reg 25 <<< 5) - 32#64
      | .last => s.reg 24 | .neg => s.reg 20 + 1582144#64) ∧
    t.reg 11 = (match b with
      | .mul => s.reg 20 + 1582080#64 | .sub => s.reg 20 + 1582144#64
      | .last => s.reg 20 + s.reg 19 | .neg => s.reg 24) ∧
    (b ≠ .neg → t.reg 12 = (match b with | .sub => s.reg 24 + (s.reg 25 <<< 5) | _ => s.reg 20 + 1582144#64)) := by
  cases b <;> simp (config := {decide := true}) [Keep,args,execute,code,ins,lift,mov,add,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.put,CPU.advance,CPU.reg,pc,offset,call,BitVec.add_assoc]
  all_goals bv_omega

theorem same_log (_c : Context) (b : Step) (s t : CPU)
    (pc : s.pc = t.pc) :
    observations (code b) s = observations (code b) t := by
  cases b <;> simp (config := {decide := true}) [observations,code,add,mov,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc]

#print axioms setup
#print axioms same_log
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.FactorCall
