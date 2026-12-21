import Proofs.KzgRecoverCellsAndKzgProofs.ARMPublishAfter
import Proofs.KzgRecoverCellsAndKzgProofs.ARMFinish
import Proofs.KzgRecoverCellsAndKzgProofs.RecoveredBuffer
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Success

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Crypto.BlsFp12Conjugate.ARM64 (move)

open Publish (After)
open Blocks (returned returnLog)

def offset : Nat := 1072
def code := Finish.status

def checked :=
  checkStraightLine (Calls.program .recover) offset code

theorem linked : checked = true := by
  decide +kernel

def Grants (_c : Context) (s : State) :=
  (runDecoded code s).status = .Running

theorem replay {c : Context} (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 offset)
    (image : Installed c s) (grants : Grants c s) :
    Path c s (decodedEvents code s) (runDecoded code s) := by
  exact Placed.sequence (instructions := code) (start := offset)
    (linked) pc image grants

variable {c : Context} {l : Layout} {v : Input} {s t u w : State}

def mark (s : State) := runDecoded Finish.status s
def events (s : State) := decodedEvents Finish.status s

theorem effect (h : After c l v u s) :
    (mark s).pc = c.base + BitVec.ofNat 64 (Blocks.offset .restore) ∧
    (mark s).sp = (stack u).body ∧ (mark s).mem = s.mem ∧
    (mark s).readReg64 .x0 = 0 ∧ (mark s).status = .Running := by
  simp (config := {decide := true}) [mark,Finish.status,runDecoded,execInstWithSvc,execMoveWide,
    State.writeReg,State.writeReg64,State.readReg64,State.advancePC,RegFile.read,RegFile.write,
    h.site,h.top,h.live,Blocks.offset,BitVec.add_assoc]

theorem same (h : After c l v u s) (k : After c l v w t) (sp : s.sp = t.sp) :
    events s = events t := by
  simp [events,Finish.status,decodedEvents,instructionObservation,dataAccesses,h.site,k.site,
    execInstWithSvc,execMoveWide,State.advancePC,State.writeReg64,State.writeReg,sp]

#print axioms linked
#print axioms replay
#print axioms effect
#print axioms same
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Success
