import Proofs.KzgRecoverCellsAndKzgProofs.RISCVPublishLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Publish
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)

variable {c : Context} {s u : CPU}

def target (c : Context) := CellRoutine.target call c.base
def resume (c : Context) := CellRoutine.link 4 call c.base

attribute [local irreducible] args

theorem Ready.fields (h : Ready c s) :
    let t := launch c s
    t.reg 2 = s.reg 2 ∧
    t.reg 10 = s.reg 9 ∧
    t.reg 11 = s.reg 26 ∧
    t.reg 12 = s.reg 19 ∧
    t.reg 13 = s.reg 21 ∧
    t.reg 14 = s.reg 22 ∧
    t.reg 1 = resume c ∧ t.pc = Publish.target c := by
  obtain ⟨keep,_,_,a,d,e,f,g⟩ := setup c s h.pc
  have fields (z : CPU) :
      let t := Calls.entered call c.base z
      t.reg 2 = z.reg 2 ∧
      t.reg 13 = z.reg 13 ∧ t.reg 14 = z.reg 14 ∧
      t.reg 10 = z.reg 10 ∧ t.reg 11 = z.reg 11 ∧ t.reg 12 = z.reg 12 ∧
      t.reg 1 = resume c ∧ t.pc = Publish.target c := by
    simp (config := {decide := true}) [Calls.entered,resume,Publish.target,CPU.reg,CPU.put]
  obtain ⟨stack,ff,gg,aa,dd,ee,rest⟩ := fields (args c s)
  exact ⟨stack.trans keep.1,aa.trans a,dd.trans d,ee.trans e,ff.trans f,gg.trans g,rest⟩

private theorem sameMemory (op : CellRoutine.Call) (c : Context) (x y z : CPU)
    (step : y = Calls.entered op c.base z) (mem : z.mem = x.mem) :
    y.mem.cells = x.mem.cells := by
  subst y
  simp only [Calls.entered,CPU.put,mem]

theorem Ready.stable (h : Ready c s) :
    (launch c s).mem.cells = s.mem.cells :=
  sameMemory call c s (launch c s) (args c s) (launch.eq_def c s) (setup c s h.pc).2.1

#print axioms Ready.stable
#print axioms Ready.fields
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Publish
