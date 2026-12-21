import Proofs.KzgRecoverCellsAndKzgProofs.ARMProductLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Products
open Crypto.Baseline (Address)
open Pointwise (Stage)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {b : Stage} {s u : State}

def target (c : Context) (b : Stage) := CellRoutine.target (call b) c.base
def resume (c : Context) (b : Stage) := CellRoutine.link 4 (call b) c.base

attribute [local irreducible] args

theorem Ready.fields (h : Ready c b s) :
    let t := launch c b s
    t.sp = s.sp ∧
    t.readReg64 .x0 = left b s ∧
    t.readReg64 .x1 = right b s ∧
    t.readReg64 .x2 = dest s ∧
    t.readReg64 .lr = resume c b ∧ t.pc = Products.target c b := by
  obtain ⟨keep,_,_,a,d,e⟩ := setup c b s h.pc
  have fields (z : State) :
      let t := Calls.entered (call b) c.base z
      t.sp = z.sp ∧
      t.readReg64 .x0 = z.readReg64 .x0 ∧ t.readReg64 .x1 = z.readReg64 .x1 ∧ t.readReg64 .x2 = z.readReg64 .x2 ∧
      t.readReg64 .lr = resume c b ∧ t.pc = Products.target c b := by
    simp (config := {decide := true}) [Calls.entered,resume,Products.target,State.setPC,State.readReg64,State.writeReg64,
      RegFile.read,RegFile.write]
  obtain ⟨stack,aa,dd,ee,rest⟩ := fields (args c b s)
  exact ⟨stack.trans keep.1,aa.trans a,dd.trans d,ee.trans e,rest⟩

theorem Ready.public (h : Ready c b s) (k : Ready c b u)
    (stack : s.sp = u.sp)
    (hl : left b s = left b u) (hr : right b s = right b u) (hd : dest s = dest u) :
    let t := launch c b s
    let z := launch c b u
    t.sp = z.sp ∧
    t.readReg64 .x0 = z.readReg64 .x0 ∧ t.readReg64 .x1 = z.readReg64 .x1 ∧
    t.readReg64 .lr = z.readReg64 .lr ∧
    t.readReg64 .x2 = z.readReg64 .x2 := by
  obtain ⟨sp,a,d,e,f,_⟩ := h.fields
  obtain ⟨zp,aa,dd,ee,ff,_⟩ := k.fields
  dsimp only
  rw [sp,zp,stack,a,aa,hl,d,dd,hr,e,ee,hd]
  exact ⟨rfl,rfl,rfl,f.trans ff.symm,rfl⟩

#print axioms Ready.fields
#print axioms Ready.public
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Products
