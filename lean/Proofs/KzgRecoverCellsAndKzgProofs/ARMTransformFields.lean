import Proofs.KzgRecoverCellsAndKzgProofs.ARMTransformLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Transform
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {b : Step} {s u : State}

def target (c : Context) (b : Step) := CellRoutine.target (call b) c.base
def resume (c : Context) (b : Step) := CellRoutine.link 4 (call b) c.base

attribute [local irreducible] args

theorem Ready.fields (h : Ready c b s) :
    let t := launch c b s
    t.sp = s.sp ∧
    t.readReg64 .x0 = (match b with | .roots | .reduced => order c b | .reverse => s.readReg64 .x28) ∧
    t.readReg64 .x1 = (match b with | .roots => s.readReg64 .x22 + 524288#64 | .reduced => s.readReg64 .x22 + 1572864#64 | .reverse => order c b) ∧
    (b = .reverse → t.readReg64 .x2 = order c b + 8#64) ∧
    t.readReg64 .lr = resume c b ∧ t.pc = Transform.target c b := by
  obtain ⟨keep,_,_,a,d,e⟩ := setup c b s h.pc
  have fields (z : State) :
      let t := Calls.entered (call b) c.base z
      t.sp = z.sp ∧
      t.readReg64 .x0 = z.readReg64 .x0 ∧ t.readReg64 .x1 = z.readReg64 .x1 ∧ t.readReg64 .x2 = z.readReg64 .x2 ∧
      t.readReg64 .lr = resume c b ∧ t.pc = Transform.target c b := by
    simp (config := {decide := true}) [Calls.entered,resume,Transform.target,State.setPC,State.readReg64,State.writeReg64,
      RegFile.read,RegFile.write]
  obtain ⟨stack,aa,dd,ee,rest⟩ := fields (args c b s)
  cases b <;> exact ⟨stack.trans keep.1,aa.trans a,dd.trans d,fun eq => ee.trans (e eq),rest⟩

theorem Ready.public (h : Ready c b s) (k : Ready c b u)
    (stack : s.sp = u.sp)
    (table : s.readReg64 .x22 = u.readReg64 .x22)
    (extended : b = .reverse → s.readReg64 .x28 = u.readReg64 .x28) :
    let t := launch c b s
    let z := launch c b u
    t.sp = z.sp ∧
    t.readReg64 .x0 = z.readReg64 .x0 ∧ t.readReg64 .x1 = z.readReg64 .x1 ∧
    t.readReg64 .lr = z.readReg64 .lr ∧
    (b = .reverse → t.readReg64 .x2 = z.readReg64 .x2) := by
  obtain ⟨sp,a,d,e,f,_⟩ := h.fields
  obtain ⟨zp,aa,dd,ee,ff,_⟩ := k.fields
  dsimp only
  cases b <;> rw [f,ff,sp,zp,stack,a,aa,d,dd] <;>
    first | rw [extended rfl] | rw [table]
  all_goals
    exact ⟨rfl,rfl,rfl,rfl,fun eq => (e eq).trans (ee eq).symm⟩

#print axioms Ready.fields
#print axioms Ready.public
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Transform
