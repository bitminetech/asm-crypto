import Proofs.KzgRecoverCellsAndKzgProofs.ARMOrderFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending


def move (b : Block) (s : State) := runDecoded (code b) s
def blockLog (b : Block) (s : State) := decodedEvents (code b) s

def At (c : Context) (b : Block) (s : State) :=
  s.pc = c.base + BitVec.ofNat 64 (offset b)

structure Permit (c : Context) (l : Layout) (v : Input) (u : State) : Prop where
  entry : Entry l v u
  start : ∀ s, Passed c l v u s → Grants c .init s
  test : ∀ i s, Cursor c l v u i s → At c .test s → i < v.indices.length → Grants c .test s
  read : ∀ i s, Cursor c l v u i s → At c .compare s → i+1 < v.indices.length → Grants c .compare s
  back : ∀ i s, Cursor c l v u i s → At c .back s → i+1 < v.indices.length → Grants c .back s
  errorCode : ∀ s, Frame c l v u s → At c .reject s → Grants c .reject s

variable {c : Context} {l : Layout} {v : Input} {u w s t : State} {i : Nat}

theorem beginLoop (h : Passed c l v u s) :
    Cursor c l v u 0 (move .init s) ∧ At c .test (move .init s) := by
  have fr : Frame c l v u s := ⟨h.ready,h.kept,h.saved,h.image⟩
  have eq : Keep s (move .init s) ∧ (move .init s).readReg64 .x26 = 1 ∧
      (move .init s).pc = s.pc + 4#64 := by
    simp (config := {decide := true}) [Keep,bank,move,code,runDecoded,execInstWithSvc,
      execMoveWide,State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,RegFile.write]
  refine ⟨⟨fr.keep eq.1,by rw [eq.2.1]; rfl⟩,?_⟩
  rw [At,eq.2.2,h.pc,BitVec.add_assoc]
  rfl

theorem report (h : Frame c l v u s) (pos : At c .reject s) :
    Frame c l v u (move .reject s) ∧ (move .reject s).pc = c.base + 1236#64 ∧
      (move .reject s).readReg64 .x0 = 18 := by
  change s.pc = c.base + 1232#64 at pos
  refine ⟨h.keep ?_,?_⟩
  all_goals
    simp (config := {decide := true}) [Keep,bank,move,code,runDecoded,execInstWithSvc,
      execMoveWide,State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,
      RegFile.write,pos,BitVec.add_assoc]

#print axioms beginLoop
#print axioms report
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
