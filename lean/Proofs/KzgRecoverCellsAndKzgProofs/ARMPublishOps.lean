import Proofs.KzgRecoverCellsAndKzgProofs.ARMReconstructionPlan
import Proofs.KzgRecoverCellsAndKzgProofs.ARMFinish
import Proofs.KzgRecoverCellsAndKzgProofs.RecoveredBuffer
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Publish

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Crypto.BlsFp12Conjugate.ARM64 (move)

def call : CellRoutine.Call := Finish.site

def offset : Nat := 1048

def code : List Instr :=
  [move .x0 .x19,move .x1 .x26,.addSubImm .W64 .ADD .x2 .x22 128 true,
    move .x3 .x23,move .x4 .x24]

def checked :=
  checkStraightLine (Calls.program .recover) offset code

theorem linked : checked = true := by
  decide +kernel

theorem member : call ∈ Calls.calls .recover := by
  decide +kernel

def Grants (_c : Context) (s : State) :=
  (runDecoded code s).status = .Running

theorem replay {c : Context} (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 offset)
    (image : Installed c s) (grants : Grants c s) :
    Path c s (decodedEvents code s) (runDecoded code s) := by
  exact Placed.sequence (instructions := code) (start := offset)
    (linked) pc image grants

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Publish
