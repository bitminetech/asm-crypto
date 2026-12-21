import Proofs.KzgRecoverCellsAndKzgProofs.RISCVReject
import Proofs.KzgBatchImages.RISCVIndexFlow
import Proofs.KzgBatchImages.RISCVShort
import Proofs.KzgVerifyCellKzgProofBatch.RISCVPlaced

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 64000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks

open Crypto.Kzg.BatchImages.RISCV64 (startCode reportShort ops leave)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants observations)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.BlsXmd.RISCV64 (br)

abbrev lower := Crypto.AES128CTR.RISCV64.Op.core

open Crypto.BlsXmd.RISCV64 (ins ld mov li)

def pointer (r : BitVec 5) := [ld 5 r 8,ins (.add r r 5) 2]

inductive Part where
  | save | capacity | advance | length | low | high | pointers | checkResult | zero | restore | short | shortLeave | mismatch | mismatchLeave | few | fewLeave | many

def offset : Part → Nat
  | .save => 0
  | .capacity => 40
  | .advance => 58
  | .length => 64
  | .low => 72
  | .high => 80
  | .pointers => 88
  | .checkResult => 110
  | .zero => 1102
  | .restore => 1104
  | .short => 1134
  | .shortLeave => 1136
  | .mismatch => 1166
  | .mismatchLeave => 1168
  | .few => 1198
  | .fewLeave => 1200
  | .many => 1230

def code : Part → List Op
  | .save => startCode .recover
  | .capacity => ops false
  | .advance => [ins (.addi 20 20 8) 2,ld 23 18 16]
  | .length => BatchImages.RISCV64.Lengths.ops .receivedCells
  | .low => Range.low
  | .high => Range.high
  | .pointers => [ins (.addi 11 18 16)] ++ pointer 18 ++ pointer 19 ++ [mov 10 18]
  | .checkResult => [br .ne 10 0 994]
  | .zero => [li 10 0]
  | .restore => leave .recover
  | .short => [reportShort]
  | .shortLeave => leave .recover
  | .mismatch => Gate.errorOps .mismatch
  | .mismatchLeave => leave .recover
  | .few => Gate.errorOps .few
  | .fewLeave => leave .recover
  | .many => Gate.errorOps .many

theorem checkResult (v : Input) :
    code .checkResult = BatchImages.IndexCheck.RISCV64.test (.recover v) := rfl

def checked (k : Part) :=
  Placed.checkFragment .recover (offset k) ((code k).map lower)

theorem bound (k : Part) : checked k = true := by
  cases k
  all_goals decide +kernel

theorem log (xs : List Op) (s : CPU) :
    Crypto.AES128CTR.RISCV64.observations (xs.map lower) s = observations xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change i.accesses s :: Crypto.AES128CTR.RISCV64.observations (tail.map lower) (i.step s) = _
    rw [ih]
    rfl

theorem replay {base : Address} (k : Part) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (offset k))
    (image : Placed.Installed .recover base s)
    (entry : CodeGrants (Calls.bytes .recover) base s)
    (grants : DataGrants ((code k).map lower) s) :
    Placed.Path .recover base s (observations (code k) s) (execute (code k) s) := by
  have path := Placed.fragment_replay (off := offset k) (ops := (code k).map lower)
    (bound k) pc image entry grants
  rwa [log,Crypto.AES128CTR.RISCV64.run_core] at path

#print axioms bound
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
