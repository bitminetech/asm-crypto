import Proofs.KzgRecoverCellsAndKzgProofs.ARMRootIndexPair
import Proofs.KzgRecoverCellsAndKzgProofs.ShortCopy

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.WordLoop

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)
open Blocks (Context Installed Path)


inductive Site where
  | one | root | lead | stride

def offset : Site → Nat
  | .one => 436
  | .root => 508
  | .lead => 536
  | .stride => 696

def code : Site → List Instr
  | .one => [.ldp .W64 false .x9 .x10 (.Offset .x11 0),.stp .W64 .x9 .x10 (.Offset .x12 0),
    .ldp .W64 false .x9 .x10 (.Offset .x11 16),.stp .W64 .x9 .x10 (.Offset .x12 16)]
  | .root | .lead => [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16),.stp .W64 .x9 .x10 (.PostIndex .x12 16),
    .ldp .W64 false .x9 .x10 (.PostIndex .x11 16),.stp .W64 .x9 .x10 (.PostIndex .x12 16)]
  | .stride => [.ldp .W64 false .x12 .x13 (.Offset .x10 0),.stp .W64 .x12 .x13 (.Offset .x11 0),
    .ldp .W64 false .x12 .x13 (.Offset .x10 16),.stp .W64 .x12 .x13 (.Offset .x11 16)]

def checked (k : Site) :=
  checkStraightLine (Calls.program .recover) (offset k) (code k)

theorem linked (k : Site) : checked k = true := by
  cases k
  all_goals decide +kernel

def Grants (_c : Context) (b : Site) (s : State) :=
  (runDecoded (code b) s).status = .Running

theorem replay {c : Context} (b : Site) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (decodedEvents (code b) s) (runDecoded (code b) s) := by
  exact Placed.sequence (instructions := code b) (start := offset b) (linked b) pc image grants

#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.WordLoop
