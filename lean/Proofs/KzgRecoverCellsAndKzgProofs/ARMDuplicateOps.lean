import Proofs.KzgRecoverCellsAndKzgProofs.ARMStridePlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Duplicate

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)
open Blocks (Context Installed Path)

open Crypto.BlsFp12Conjugate.ARM64 (move)

inductive Block where
  | forward | shifted

def site : Block → Move.Site
  | .forward => .forward
  | .shifted => .shifted

def offset : Block → Nat
  | .forward => 720
  | .shifted => 888

def code : Block → List Instr
  | .forward => [.addSubImm .W64 .ADD .x28 .x22 256 true,move .x9 .x28,
    move .x10 .x27,.moveWide .W64 .MOVZ .x11 16384 0]
  | .shifted => [move .x9 .x28,move .x10 .x27,.moveWide .W64 .MOVZ .x11 16384 0]

def after (b : Block) := (site b).after

def checked (k : Block) :=
  checkStraightLine (Calls.program .recover) (offset k) (code k)

theorem linked (k : Block) : checked k = true := by
  cases k
  all_goals decide +kernel

def Grants (_c : Context) (b : Block) (s : State) :=
  (runDecoded (code b) s).status = .Running

theorem replay {c : Context} (b : Block) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (decodedEvents (code b) s) (runDecoded (code b) s) := by
  exact Placed.sequence (instructions := code b) (start := offset b) (linked b) pc image grants

#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Duplicate
