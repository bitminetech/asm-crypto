import Proofs.KzgVerifyCellKzgProofBatch.X86PrefixTrace
import Proofs.KzgVerifyCellKzgProofBatch.X86Placed

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 64000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks

open Crypto.Kzg.BatchImages.X86_64 (startCode reportShort cellJump leave)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.Baseline (Address Authority)
open X86
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block (family replay_sequence checkSequence)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

inductive Part where
  | save | capacity | advanceWork | compare (k : Counts.Field) | pointers
  | short | mismatch | restore | checkResult

def offset : Part → Nat
  | .save => 0
  | .capacity => 44
  | .advanceWork => 67
  | .compare k => (BatchImages.X86_64.Lengths.site k.key).offset
  | .pointers => 102
  | .short => 2345
  | .mismatch => 2352
  | .restore => 2327
  | .checkResult => 144

def code : Part → List Instr
  | .save => startCode .cell
  | .capacity => guardOps
  | .advanceWork => [advance]
  | .compare k => BatchImages.X86_64.Lengths.ops k.key
  | .pointers => Payload.ops
  | .short => [reportShort,cellJump]
  | .mismatch => CountChecks.errorOps
  | .restore => leave .cell
  | .checkResult => [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .ne 2174,6⟩]

theorem checkResult (v : Input) :
    code .checkResult = BatchImages.IndexCheck.X86_64.test (.cell v) := rfl

def checked (adx : Bool) (k : Part) :=
  checkSequence (Calls.bytes adx .verify) (offset k) (code k)

theorem bound (adx : Bool) (k : Part) : checked adx k = true := by
  cases k <;> cases adx <;> try (rename_i j; cases j)
  all_goals decide +kernel

theorem log (k : Part) (s : Cpu) : eventsFor (code k) s = rangeEvents (code k) s := by
  cases k <;> try (rename_i j; cases j)
  all_goals rfl

theorem replay {base : Address} {auth : Authority} (adx : Bool) (k : Part) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (offset k))
    (text : CodeAuthority (Calls.bytes adx .verify) base auth)
    (image : loaded (Calls.bytes adx .verify) base s)
    (rights : Crypto.Kzg.CellChallenge.X86_64.Ready auth s (code k)) :
    LinkedReplay (family (Calls.bytes adx .verify) base) auth s
      (rangeEvents (code k) s) (X86.run (code k) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := offset k) (ops := code k)
    (bound adx k) pc text image rights
  rwa [events,log] at path

#print axioms bound
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks
