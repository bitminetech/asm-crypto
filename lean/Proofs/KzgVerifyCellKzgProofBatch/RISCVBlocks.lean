import Proofs.KzgVerifyCellKzgProofBatch.RISCVPrefixTrace
import Proofs.KzgVerifyCellKzgProofBatch.RISCVPlaced

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 64000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks

open Crypto.Kzg.BatchImages.RISCV64 (startCode reportShort cellJump leave)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants observations)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.BlsXmd.RISCV64 (br)

abbrev lower := Crypto.AES128CTR.RISCV64.Op.core

inductive Part where
  | save | capacity | advanceWork | compare (k : Counts.Field) | pointers
  | short | mismatch | restore | checkResult

def offset : Part → Nat
  | .save => 0
  | .capacity => 46
  | .advanceWork => 62
  | .compare k => (BatchImages.RISCV64.Lengths.site k.key).offset
  | .pointers => 88
  | .short => 1366
  | .mismatch => 1370
  | .restore => 1336
  | .checkResult => 122

def code : Part → List Op
  | .save => startCode .cell
  | .capacity => guardOps
  | .advanceWork => [advance]
  | .compare k => BatchImages.RISCV64.Lengths.ops k.key
  | .pointers => Payload.ops
  | .short => [reportShort,cellJump]
  | .mismatch => CountChecks.errorOps
  | .restore => leave .cell
  | .checkResult => [br .ne 10 0 1214]

theorem checkResult (v : Input) :
    code .checkResult = BatchImages.IndexCheck.RISCV64.test (.cell v) := rfl

def checked (k : Part) :=
  Placed.checkFragment .verify (offset k) ((code k).map lower)

theorem bound (k : Part) : checked k = true := by
  cases k <;> try (rename_i j; cases j)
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
    (image : Placed.Installed .verify base s)
    (entry : CodeGrants (Calls.bytes .verify) base s)
    (grants : DataGrants ((code k).map lower) s) :
    Placed.Path .verify base s (observations (code k) s) (execute (code k) s) := by
  have path := Placed.fragment_replay (off := offset k) (ops := (code k).map lower)
    (bound k) pc image entry grants
  rwa [log,Crypto.AES128CTR.RISCV64.run_core] at path

#print axioms bound
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks
