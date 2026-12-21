import Proofs.KzgRecoverCellsAndKzgProofs.ARMProductWrite

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.ProductCopy

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Pointwise (Stage)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)
open Blocks (Context Installed Path)


def offset : Stage → Nat
  | .times => 820
  | .quotient => 1000

def code (_b : Stage) := WordLoop.code .root

def checked (k : Stage) :=
  checkStraightLine (Calls.program .recover) (offset k) (code k)

theorem linked (k : Stage) : checked k = true := by
  cases k
  all_goals decide +kernel

def Grants (_c : Context) (b : Stage) (s : State) :=
  (runDecoded (code b) s).status = .Running

theorem replay {c : Context} (b : Stage) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (decodedEvents (code b) s) (runDecoded (code b) s) := by
  exact Placed.sequence (instructions := code b) (start := offset b) (linked b) pc image grants

#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.ProductCopy
