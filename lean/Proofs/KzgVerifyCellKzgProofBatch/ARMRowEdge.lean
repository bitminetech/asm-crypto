import Proofs.KzgVerifyCellKzgProofBatch.ARMRowReturn
import Proofs.BlsFp12Conjugate.ARMCode

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows.Edge

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12Conjugate.ARM64 (move)

inductive Kind where
  | reject (proof : Bool)
  | beginLoop (proof : Bool)

def offset : Kind → Nat
  | .reject proof => next (if proof then .proofs else .commitments) false
  | .beginLoop proof => (site (if proof then .cells else .commitments)).stop

def code : Kind → List Instr
  | .reject false => [.moveWide .W64 .MOVZ .x0 13 0,.b (-52#64)]
  | .reject true => [.moveWide .W64 .MOVZ .x0 14 0,.b (-60#64)]
  | .beginLoop _ => reset

def checked (b : Kind) :=
  checkStraightLine (Calls.program .verify) (offset b) (code b)

theorem linked (b : Kind) : checked b = true := by
  cases b <;> cases ‹Bool› <;> decide +kernel

def Grants (_c : Context) (b : Kind) (s : State) :=
  (runDecoded (code b) s).status = .Running

theorem replay {c : Context} (b : Kind) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (decodedEvents (code b) s) (runDecoded (code b) s) := by
  exact Placed.sequence (instructions := code b) (start := offset b)
    (linked b) pc image grants

#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows.Edge
