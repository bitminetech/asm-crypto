import Proofs.KzgRecoverCellsAndKzgProofs.RISCVSpectralLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Spectral
open Transforms (Step)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)

variable {c : Context} {b : Step} {s u : CPU}

def target (c : Context) (b : Step) := CellRoutine.target (call b) c.base
def resume (c : Context) (b : Step) := CellRoutine.link 4 (call b) c.base

attribute [local irreducible] args

theorem Ready.fields (h : Ready c b s) :
    let t := launch c b s
    t.reg 2 = s.reg 2 ∧
    t.reg 10 = values b s ∧
    t.reg 11 = order c ∧
    t.reg 12 = table b s ∧
    t.reg 13 = direction c b ∧
    t.reg 1 = resume c b ∧ t.pc = Spectral.target c b := by
  obtain ⟨keep,_,_,a,d,e,f⟩ := setup c b s h.pc
  have fields (z : CPU) :
      let t := Calls.entered (call b) c.base z
      t.reg 2 = z.reg 2 ∧
      t.reg 13 = z.reg 13 ∧
      t.reg 10 = z.reg 10 ∧ t.reg 11 = z.reg 11 ∧ t.reg 12 = z.reg 12 ∧
      t.reg 1 = resume c b ∧ t.pc = Spectral.target c b := by
    simp (config := {decide := true}) [Calls.entered,resume,Spectral.target,CPU.reg,CPU.put]
  obtain ⟨stack,ff,aa,dd,ee,rest⟩ := fields (args c b s)
  exact ⟨stack.trans keep.1,aa.trans a,dd.trans d,ee.trans e,ff.trans f,rest⟩

#print axioms Ready.fields
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Spectral
