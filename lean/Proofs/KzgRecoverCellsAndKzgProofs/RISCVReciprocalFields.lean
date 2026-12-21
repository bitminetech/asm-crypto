import Proofs.KzgRecoverCellsAndKzgProofs.RISCVReciprocalLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Inverting
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)

variable {c : Context} {s u : CPU}

def target (c : Context) := CellRoutine.target (call) c.base
def resume (c : Context) := CellRoutine.link 4 (call) c.base

attribute [local irreducible] args

theorem Ready.fields (h : Ready c s) :
    let t := launch c s
    t.reg 2 = s.reg 2 ∧
    t.reg 10 = values s ∧
    t.reg 11 = order c ∧
    t.reg 12 = table s ∧
    t.reg 1 = resume c ∧ t.pc = Inverting.target c := by
  obtain ⟨keep,_,_,a,d,e⟩ := setup c s h.pc
  have fields (z : CPU) :
      let t := Calls.entered (call) c.base z
      t.reg 2 = z.reg 2 ∧
      t.reg 10 = z.reg 10 ∧ t.reg 11 = z.reg 11 ∧ t.reg 12 = z.reg 12 ∧
      t.reg 1 = resume c ∧ t.pc = Inverting.target c := by
    simp (config := {decide := true}) [Calls.entered,resume,Inverting.target,CPU.reg,CPU.put]
  obtain ⟨stack,aa,dd,ee,rest⟩ := fields (args c s)
  exact ⟨stack.trans keep.1,aa.trans a,dd.trans d,ee.trans e,rest⟩

#print axioms Ready.fields
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Inverting
