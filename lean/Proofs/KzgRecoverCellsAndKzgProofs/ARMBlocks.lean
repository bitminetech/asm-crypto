import Proofs.KzgRecoverCellsAndKzgProofs.ARMReject
import Proofs.KzgBatchImages.ARMIndexFlow
import Proofs.KzgBatchImages.ARMShort
import Proofs.KzgVerifyCellKzgProofBatch.ARMPlaced

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 64000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks

open Crypto.Kzg.BatchImages.ARM64 (startCode reportShort guardOps leave)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)

open Crypto.BlsFp12Conjugate.ARM64 (move)

def pointer (r : Reg) : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset r 8),.addSubShift .W64 .ADD r r .x9 .LSL 0]

inductive Part where
  | save | capacity | advance | length | low | high | pointers | checkResult | zero | restore | short | shortLeave | mismatch | mismatchLeave | few | fewLeave | many | manyLeave

def offset : Part → Nat
  | .save => 0
  | .capacity => 52
  | .advance => 72
  | .length => 80
  | .low => 92
  | .high => 100
  | .pointers => 108
  | .checkResult => 136
  | .zero => 1072
  | .restore => 1076
  | .short => 1104
  | .shortLeave => 1108
  | .mismatch => 1136
  | .mismatchLeave => 1140
  | .few => 1168
  | .fewLeave => 1172
  | .many => 1200
  | .manyLeave => 1204

def code : Part → List Instr
  | .save => startCode .recover
  | .capacity => guardOps false
  | .advance => [.addSubImm .W64 .ADD .x22 .x22 8 false, .ldr .W64 .X64 false .x25 (.Offset .x20 16)]
  | .length => BatchImages.ARM64.Lengths.ops .receivedCells
  | .low => Range.low
  | .high => Range.high
  | .pointers => [.addSubImm .W64 .ADD .x1 .x20 16 false] ++ pointer .x20 ++ pointer .x21 ++ [move .x0 .x20]
  | .checkResult => [.cbz .W64 true .x0 940]
  | .zero => [.moveWide .W64 .MOVZ .x0 0 0]
  | .restore => leave .recover
  | .short => [reportShort]
  | .shortLeave => leave .recover
  | .mismatch => Gate.errorOps .mismatch
  | .mismatchLeave => leave .recover
  | .few => Gate.errorOps .few
  | .fewLeave => leave .recover
  | .many => Gate.errorOps .many
  | .manyLeave => leave .recover

theorem checkResult (v : Input) :
    code .checkResult = BatchImages.IndexCheck.ARM64.test (.recover v) := rfl

def checked (k : Part) :=
  checkStraightLine (Calls.program .recover) (offset k) (code k)

theorem bound (k : Part) : checked k = true := by
  cases k
  all_goals decide +kernel

theorem replay {base : Address} (k : Part) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (offset k))
    (loaded : (Calls.program .recover base).CodeLoaded s.mem)
    (live : (runDecoded (code k) s).status = .Running) :
    LinkedExecution (fun _ : Unit => Calls.program .recover base) s
      (decodedEvents (code k) s) (runDecoded (code k) s) :=
  Placed.sequence (instructions := code k) (start := offset k) (bound k) pc loaded live

#print axioms bound
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
