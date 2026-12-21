import Proofs.KzgRecoverCellsAndKzgProofs.ARMPublishLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Publish
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {s u : State}

def target (c : Context) := CellRoutine.target call c.base
def resume (c : Context) := CellRoutine.link 4 call c.base

attribute [local irreducible] args

theorem Ready.fields (h : Ready c s) :
    let t := launch c s
    t.sp = s.sp ∧
    t.readReg64 .x0 = s.readReg64 .x19 ∧
    t.readReg64 .x1 = s.readReg64 .x26 ∧
    t.readReg64 .x2 = s.readReg64 .x22 + 524288#64 ∧
    t.readReg64 .x3 = s.readReg64 .x23 ∧
    t.readReg64 .x4 = s.readReg64 .x24 ∧
    t.readReg64 .lr = resume c ∧ t.pc = Publish.target c := by
  obtain ⟨keep,_,_,a,d,e,f,g⟩ := setup c s h.pc
  have fields (z : State) :
      let t := Calls.entered call c.base z
      t.sp = z.sp ∧
      t.readReg64 .x0 = z.readReg64 .x0 ∧ t.readReg64 .x1 = z.readReg64 .x1 ∧ t.readReg64 .x2 = z.readReg64 .x2 ∧
      t.readReg64 .x3 = z.readReg64 .x3 ∧ t.readReg64 .x4 = z.readReg64 .x4 ∧
      t.readReg64 .lr = resume c ∧ t.pc = Publish.target c := by
    simp (config := {decide := true}) [Calls.entered,resume,Publish.target,State.setPC,State.readReg64,State.writeReg64,
      RegFile.read,RegFile.write]
  obtain ⟨stack,aa,dd,ee,ff,gg,rest⟩ := fields (args c s)
  exact ⟨stack.trans keep.1,aa.trans a,dd.trans d,ee.trans e,ff.trans f,gg.trans g,rest⟩

theorem Ready.stable (h : Ready c s) :
    (launch c s).mem.cells = s.mem.cells := by
  have mem := (setup c s h.pc).2.1
  unfold launch
  exact congrArg Arm64.Memory.cells mem

#print axioms Ready.stable
#print axioms Ready.fields
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Publish
