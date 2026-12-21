import Proofs.KzgRecoverCellsAndKzgProofs.RISCVTransformLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Transform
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
    t.reg 10 = (match b with | .roots | .reduced => order c b | .reverse => s.reg 26) ∧
    t.reg 11 = (match b with | .roots => s.reg 20 + 524288#64 | .reduced => s.reg 20 + 1572864#64 | .reverse => order c b) ∧
    (b = .reverse → t.reg 12 = order c b + 8#64) ∧
    t.reg 1 = resume c b ∧ t.pc = Transform.target c b := by
  obtain ⟨keep,_,_,a,d,e⟩ := setup c b s h.pc
  have fields (z : CPU) :
      let t := Calls.entered (call b) c.base z
      t.reg 2 = z.reg 2 ∧
      t.reg 10 = z.reg 10 ∧ t.reg 11 = z.reg 11 ∧ t.reg 12 = z.reg 12 ∧
      t.reg 1 = resume c b ∧ t.pc = Transform.target c b := by
    simp (config := {decide := true}) [Calls.entered,resume,Transform.target,CPU.reg,CPU.put]
  obtain ⟨stack,aa,dd,ee,rest⟩ := fields (args c b s)
  cases b <;> exact ⟨stack.trans keep.1,aa.trans a,dd.trans d,fun eq => ee.trans (e eq),rest⟩

theorem Ready.public (h : Ready c b s) (k : Ready c b u)
    (stack : s.reg 2 = u.reg 2)
    (table : s.reg 20 = u.reg 20)
    (extended : b = .reverse → s.reg 26 = u.reg 26) :
    let t := launch c b s
    let z := launch c b u
    t.reg 2 = z.reg 2 ∧
    t.reg 10 = z.reg 10 ∧ t.reg 11 = z.reg 11 ∧
    t.reg 1 = z.reg 1 ∧
    (b = .reverse → t.reg 12 = z.reg 12) := by
  obtain ⟨sp,a,d,e,f,_⟩ := h.fields
  obtain ⟨zp,aa,dd,ee,ff,_⟩ := k.fields
  dsimp only
  cases b <;> rw [f,ff,sp,zp,stack,a,aa,d,dd] <;>
    first | rw [extended rfl] | rw [table]
  all_goals
    exact ⟨rfl,rfl,rfl,rfl,fun eq => (e eq).trans (ee eq).symm⟩

#print axioms Ready.fields
#print axioms Ready.public
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Transform
