import Proofs.KzgRecoverCellsAndKzgProofs.ARMScreen
import Proofs.KzgRecoverCellsAndKzgProofs.Outcome

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)
open Blocks (Context Installed Path)

inductive Block where
  | init | test | compare | back | reject

def offset : Block → Nat
  | .init => 140
  | .test => 144
  | .compare => 152
  | .back => 172
  | .reject => 1232

def code : Block → List Instr
  | .init => [.moveWide .W64 .MOVZ .x26 1 0]
  | .test => [.addSubShift .W64 .SUBS .xzr .x26 .x25 .LSL 0,.bCond .CS 32]
  | .compare => [.addSubShift .W64 .ADD .x9 .x20 .x26 .LSL 3,
    .ldr .W64 .X64 false .x10 (.UnscaledOffset .x9 (-8)),.ldr .W64 .X64 false .x11 (.Offset .x9 0),
    .addSubShift .W64 .SUBS .xzr .x11 .x10 .LSL 0,.bCond .LS 1064]
  | .back => [.addSubImm .W64 .ADD .x26 .x26 1 false,.b (-32#64)]
  | .reject => [.moveWide .W64 .MOVZ .x0 18 0]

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
