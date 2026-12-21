import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOrderControl
import Proofs.KzgRecoverCellsAndKzgProofs.OrderSteps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending

open Crypto.RISCV64 (Instruction Width Branch)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins lift br)

def Keep (s t : CPU) : Prop :=
  bank t = bank s ∧ t.mem = s.mem ∧ t.reg 23 = s.reg 23

def slot (s : CPU) := (s.reg 5 <<< 3) + s.reg 18
def compared (s : CPU) := execute (code .compare) s
def bad (s : CPU) := (s.mem.read64 (slot s)).toNat ≤
  (s.mem.read64 (slot s - 8#64)).toNat
instance (s : CPU) : Decidable (bad s) := by unfold bad; infer_instance


theorem effect (s : CPU) :
    let t := compared s
    Keep s t ∧ t.reg 5 = s.reg 5 ∧
    t.pc = s.pc + (if bad s then 1114#64 else 18#64) := by
  simp (config := {decide := true}) [compared,code,Keep,bank,bad,slot,execute,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.load,CPU.reg,CPU.put,CPU.advance,Branch.taken,BitVec.ult,BitVec.sub_eq_add_neg,
    BitVec.add_assoc]
  split <;> simp_all

#print axioms effect
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
