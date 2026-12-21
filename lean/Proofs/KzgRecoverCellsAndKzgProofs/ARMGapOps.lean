import Proofs.KzgRecoverCellsAndKzgProofs.ARMScatterPlan
import Proofs.KzgRecoverCellsAndKzgProofs.GapMemory

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)
open Blocks (Context Installed Path)

inductive Block where
  | init | reset | test | find | back | save | next

def offset : Block → Nat
  | .init => 348
  | .reset => 356
  | .test => 360
  | .find => 368
  | .back => 380
  | .save => 388
  | .next => 400

def code : Block → List Instr
  | .init => [.moveWide .W64 .MOVZ .x26 0 0,.moveWide .W64 .MOVZ .x15 0 0]
  | .reset => [.moveWide .W64 .MOVZ .x9 0 0]
  | .test => [.addSubShift .W64 .SUBS .xzr .x9 .x25 .LSL 0,.bCond .CS 24]
  | .find => [.ldr .W64 .X64 false .x10 (.RegOffset .x20 .x9 .UXTX 3),
    .addSubShift .W64 .SUBS .xzr .x10 .x26 .LSL 0,.bCond .EQ 24]
  | .back => [.addSubImm .W64 .ADD .x9 .x9 1 false,.b (-24#64)]
  | .save => [.addSubImm .W64 .ADD .x10 .x22 386 true,.str .X64 .x26 (.RegOffset .x10 .x15 .UXTX 3),
    .addSubImm .W64 .ADD .x15 .x15 1 false]
  | .next => [.addSubImm .W64 .ADD .x26 .x26 1 false,
    .addSubImm .W64 .SUBS .xzr .x26 128 false,.bCond .CC (-52#64)]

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
