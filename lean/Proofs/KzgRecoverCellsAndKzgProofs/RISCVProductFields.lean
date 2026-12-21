import Proofs.KzgRecoverCellsAndKzgProofs.RISCVProductLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Products
open Crypto.Baseline (Address)
open Pointwise (Stage)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)

variable {c : Context} {b : Stage} {s u : CPU}

def target (c : Context) (b : Stage) := CellRoutine.target (call b) c.base
def resume (c : Context) (b : Stage) := CellRoutine.link 4 (call b) c.base

attribute [local irreducible] args

theorem Ready.fields (h : Ready c b s) :
    let t := launch c b s
    t.reg 2 = s.reg 2 ∧
    t.reg 10 = left b s ∧
    t.reg 11 = right b s ∧
    t.reg 12 = dest s ∧
    t.reg 1 = resume c b ∧ t.pc = Products.target c b := by
  obtain ⟨keep,_,_,a,d,e⟩ := setup c b s h.pc
  have fields (z : CPU) :
      let t := Calls.entered (call b) c.base z
      t.reg 2 = z.reg 2 ∧
      t.reg 10 = z.reg 10 ∧ t.reg 11 = z.reg 11 ∧ t.reg 12 = z.reg 12 ∧
      t.reg 1 = resume c b ∧ t.pc = Products.target c b := by
    simp (config := {decide := true}) [Calls.entered,resume,Products.target,CPU.reg,CPU.put]
  obtain ⟨stack,aa,dd,ee,rest⟩ := fields (args c b s)
  exact ⟨stack.trans keep.1,aa.trans a,dd.trans d,ee.trans e,rest⟩

theorem Ready.public (h : Ready c b s) (k : Ready c b u)
    (stack : s.reg 2 = u.reg 2)
    (hl : left b s = left b u) (hr : right b s = right b u) (hd : dest s = dest u) :
    let t := launch c b s
    let z := launch c b u
    t.reg 2 = z.reg 2 ∧
    t.reg 10 = z.reg 10 ∧ t.reg 11 = z.reg 11 ∧
    t.reg 1 = z.reg 1 ∧
    t.reg 12 = z.reg 12 := by
  obtain ⟨sp,a,d,e,f,_⟩ := h.fields
  obtain ⟨zp,aa,dd,ee,ff,_⟩ := k.fields
  dsimp only
  rw [sp,zp,stack,a,aa,hl,d,dd,hr,e,ee,hd]
  exact ⟨rfl,rfl,rfl,f.trans ff.symm,rfl⟩

#print axioms Ready.fields
#print axioms Ready.public
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Products
