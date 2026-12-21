import Proofs.KzgRecoverCellsAndKzgProofs.ARMSpectralLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Spectral
open Transforms (Step)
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
    t.readReg64 .x0 = values b s ∧
    t.readReg64 .x1 = order c ∧
    t.readReg64 .x2 = table b s ∧
    t.readReg64 .x3 = direction c b ∧
    t.readReg64 .lr = resume c b ∧ t.pc = Spectral.target c b := by
  obtain ⟨keep,_,_,a,d,e,f⟩ := setup c b s h.pc
  have fields (z : State) :
      let t := Calls.entered (call b) c.base z
      t.sp = z.sp ∧
      t.readReg64 .x0 = z.readReg64 .x0 ∧ t.readReg64 .x1 = z.readReg64 .x1 ∧ t.readReg64 .x2 = z.readReg64 .x2 ∧
      t.readReg64 .x3 = z.readReg64 .x3 ∧
      t.readReg64 .lr = resume c b ∧ t.pc = Spectral.target c b := by
    simp (config := {decide := true}) [Calls.entered,resume,Spectral.target,State.setPC,State.readReg64,State.writeReg64,
      RegFile.read,RegFile.write]
  obtain ⟨stack,aa,dd,ee,ff,rest⟩ := fields (args c b s)
  exact ⟨stack.trans keep.1,aa.trans a,dd.trans d,ee.trans e,ff.trans f,rest⟩

#print axioms Ready.fields
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Spectral
