import Proofs.KzgRecoverCellsAndKzgProofs.ARMTransformRun
import Proofs.KzgVerifyCellKzgProofBatch.TotalClear

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Clear
open Crypto.Baseline (Address)

inductive Site where
  | extended | coefficients

def Site.start : Site → Nat
  | .extended => 240
  | .coefficients => 652

def Site.loop : Site → Nat
  | .extended => 252
  | .coefficients => 664

def Site.after (a : Site) : Address := BitVec.ofNat 64 a.loop + 12#64

def Site.area : Site → Arena.Area
  | .extended => .extended
  | .coefficients => .coefficients


open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def iteration : List Instr :=
  [.stp .W64 .xzr .xzr (.PostIndex .x9 16),.addSubImm .W64 .SUBS .x10 .x10 1 false,
    .bCond .NE (-8#64)]

def checked (b : Site) :=
  checkStraightLine (Calls.program .recover) b.loop iteration

theorem linked (b : Site) : checked b = true := by
  cases b <;> decide +kernel

def Grants (_c : Context) (s : State) :=
  (runDecoded iteration s).status = .Running

theorem replay {c : Context} (b : Site) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 b.loop)
    (image : Installed c s) (grants : Grants c s) :
    Path c s (decodedEvents iteration s) (runDecoded iteration s) := by
  exact Placed.sequence (instructions := iteration) (start := b.loop)
    (linked b) pc image grants

#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Clear
