import Proofs.KzgRecoverCellsAndKzgProofs.ARMRowFlow

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)



variable {c : Context} {l : Layout} {v : Input} {u w s t : State} {i : Nat}

def first (s : State) := runDecoded (code .init) s
def again (s : State) := runDecoded (code .back) s

theorem Held.beginRows (h : Held l v u s) (pos : s.pc = c.base + 180#64) :
    Row l v u 0 (first s) ∧ (first s).pc = c.base + 184#64 ∧
    Layout.StackOnly (stack u) s.mem (first s).mem := by
  refine ⟨⟨h.same rfl rfl h.live rfl,rfl⟩,?_,fun _ _ => rfl⟩
  change s.pc + 4#64 = _
  rw [pos,BitVec.add_assoc]
  rfl

theorem Row.advance (h : Row l v u i s) (pos : s.pc = c.base + 212#64) :
    Row l v u (i+1) (again s) ∧ (again s).pc = c.base + 184#64 ∧
    Layout.StackOnly (stack u) s.mem (again s).mem := by
  rw [again,Rows.advance s]
  refine ⟨⟨h.same rfl rfl h.live rfl,?_⟩,?_,fun _ _ => rfl⟩
  · change s.readReg64 .x26 + 1 = _
    rw [h.current,BitVec.ofNat_add]; rfl
  · change s.pc + (-28#64) = _
    rw [pos,BitVec.add_assoc]
    rfl

theorem initTrace (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .init) s = decodedEvents (code .init) t := by
  simp [decodedEvents,code,instructionObservation,dataAccesses,execInstWithSvc,execMoveWide,
    State.writeReg,State.writeReg64,State.advancePC,pc,sp]

#print axioms Held.beginRows
#print axioms Row.advance
#print axioms initTrace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
