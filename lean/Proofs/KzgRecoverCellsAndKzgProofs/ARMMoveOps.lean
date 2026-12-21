import Proofs.KzgRecoverCellsAndKzgProofs.ARMZeroDone
import Proofs.KzgRecoverCellsAndKzgProofs.Transfer

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Move
open Crypto.Baseline (Address)

inductive Site where
  | cell | forward | shifted

def Site.loop : Site → Nat
  | .cell => 292
  | .forward => 736
  | .shifted => 900

def Site.after (a : Site) : Address := BitVec.ofNat 64 a.loop + 16#64

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def iteration : Site → List Instr
  | .cell => [.ldp .W64 false .x13 .x14 (.PostIndex .x11 16),.stp .W64 .x13 .x14 (.PostIndex .x10 16),
    .addSubImm .W64 .SUBS .x12 .x12 1 false,.bCond .NE (-12#64)]
  | .forward | .shifted => [.ldp .W64 false .x12 .x13 (.PostIndex .x10 16),.stp .W64 .x12 .x13 (.PostIndex .x9 16),
    .addSubImm .W64 .SUBS .x11 .x11 1 false,.bCond .NE (-12#64)]

def checked (b : Site) :=
  checkStraightLine (Calls.program .recover) b.loop (iteration b)

theorem linked (b : Site) : checked b = true := by
  cases b <;> decide +kernel

def Grants (_c : Context) (b : Site) (s : State) :=
  (runDecoded (iteration b) s).status = .Running

theorem replay {c : Context} (b : Site) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 b.loop)
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (decodedEvents (iteration b) s) (runDecoded (iteration b) s) := by
  exact Placed.sequence (instructions := iteration b) (start := b.loop)
    (linked b) pc image grants

#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Move
