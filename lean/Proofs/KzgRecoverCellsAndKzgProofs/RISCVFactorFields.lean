import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFactorLaunch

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

variable {c : Context} {b : Step} {s u : CPU}

def target (c : Context) (b : Step) := CellRoutine.target (call b) c.base
def resume (c : Context) (b : Step) := CellRoutine.link 4 (call b) c.base

attribute [local irreducible] args

theorem Ready.fields (h : Ready c b s) :
    let t := launch c b s
    t.reg 2 = s.reg 2 ∧
    t.reg 10 = (match b with
      | .mul => s.reg 24 + (s.reg 25 <<< 5) | .sub => s.reg 24 + (s.reg 25 <<< 5) - 32#64
      | .last => s.reg 24 | .neg => s.reg 20 + 1582144#64) ∧
    t.reg 11 = (match b with
      | .mul => s.reg 20 + 1582080#64 | .sub => s.reg 20 + 1582144#64
      | .last => s.reg 20 + s.reg 19 | .neg => s.reg 24) ∧
    (b ≠ .neg → t.reg 12 = (match b with | .sub => s.reg 24 + (s.reg 25 <<< 5) | _ => s.reg 20 + 1582144#64)) ∧
    t.reg 1 = resume c b ∧ t.pc = FactorCall.target c b := by
  obtain ⟨keep,_,_,a,d,e⟩ := setup c b s h.pc
  have fields (z : CPU) :
      let t := Calls.entered (call b) c.base z
      t.reg 2 = z.reg 2 ∧
      t.reg 10 = z.reg 10 ∧ t.reg 11 = z.reg 11 ∧ t.reg 12 = z.reg 12 ∧
      t.reg 1 = resume c b ∧ t.pc = FactorCall.target c b := by
    simp (config := {decide := true}) [Calls.entered,resume,FactorCall.target,CPU.reg,CPU.put]
  obtain ⟨stack,aa,dd,ee,rest⟩ := fields (args c b s)
  cases b <;> exact ⟨stack.trans keep.1,aa.trans a,dd.trans d,fun eq => ee.trans (e eq),rest⟩

theorem Ready.public (h : Ready c b s) (k : Ready c b u)
    (stack : s.reg 2 = u.reg 2)
    (h0 : s.reg 20 = u.reg 20)
    (h1 : s.reg 24 = u.reg 24)
    (h2 : s.reg 25 = u.reg 25)
    (h3 : s.reg 19 = u.reg 19) :
    let t := launch c b s
    let z := launch c b u
    t.reg 2 = z.reg 2 ∧
    t.reg 10 = z.reg 10 ∧ t.reg 11 = z.reg 11 ∧
    t.reg 1 = z.reg 1 ∧
    (b ≠ .neg → t.reg 12 = z.reg 12) := by
  obtain ⟨sp,a,d,e,f,_⟩ := h.fields
  obtain ⟨zp,aa,dd,ee,ff,_⟩ := k.fields
  dsimp only
  rw [f,ff,sp,zp,stack,a,aa,d,dd]
  refine ⟨rfl,?_,?_,rfl,fun ne => ?_⟩
  · cases b <;> simp only [h0,h1,h2]
  · cases b <;> simp only [h0,h1,h3]
  · rw [e ne,ee ne]
    cases b <;> simp only [h0,h1,h2]

#print axioms Ready.fields
#print axioms Ready.public
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.FactorCall
