import Proofs.KzgVerifyCellKzgProofBatch.ARMPrefixTrace
import Proofs.KzgVerifyCellKzgProofBatch.ARMPlaced

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 64000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks

open Crypto.Kzg.BatchImages.ARM64 (startCode reportShort cellJump leave)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)

inductive Part where
  | save | capacity | advanceWork | compare (k : Counts.Field) | pointers
  | short | mismatch | restore | checkResult

def offset : Part → Nat
  | .save => 0
  | .capacity => 64
  | .advanceWork => 84
  | .compare k => (BatchImages.ARM64.Lengths.site k.key).offset
  | .pointers => 124
  | .short => 1872
  | .mismatch => 1880
  | .restore => 1840
  | .checkResult => 168

def code : Part → List Instr
  | .save => startCode .cell
  | .capacity => guardOps
  | .advanceWork => [advance]
  | .compare k => BatchImages.ARM64.Lengths.ops k.key
  | .pointers => Payload.ops
  | .short => [reportShort,cellJump]
  | .mismatch => CountChecks.errorOps
  | .restore => leave .cell
  | .checkResult => [.cbz .W64 true .x0 1672]

theorem checkResult (v : Input) :
    code .checkResult = BatchImages.IndexCheck.ARM64.test (.cell v) := rfl

def checked (k : Part) :=
  checkStraightLine (Calls.program .verify) (offset k) (code k)

theorem bound (k : Part) : checked k = true := by
  cases k <;> try (rename_i j; cases j)
  all_goals decide +kernel

theorem replay {base : Address} (k : Part) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (offset k))
    (loaded : (Calls.program .verify base).CodeLoaded s.mem)
    (live : (runDecoded (code k) s).status = .Running) :
    LinkedExecution (fun _ : Unit => Calls.program .verify base) s
      (decodedEvents (code k) s) (runDecoded (code k) s) :=
  Placed.sequence (instructions := code k) (start := offset k) (bound k) pc loaded live

#print axioms bound
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks
