import Proofs.KzgVerifyCellKzgProofBatch.ARMValidationPair
import Proofs.KzgG1Lincomb.ARMSession

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput Path)
open Entrance.Rows (Counter)
open Arm64 (State)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256.ARM64 (frameMem)

open Crypto.Kzg.G1Lincomb.ARM64 (Events)


abbrev Observations := Events

def journal (j : Commitments.Journal) : Observations :=
  j.rounds.flatMap (fun r => r.test ++ r.args ++ r.body ++
    r.tail) ++ j.exitLog

def rows {β : Type} (body : List β → Observations) (log : ValidationLog InstructionObservation β) : Observations :=
  log.rows.flatMap (fun r => r.test ++ r.args ++ body r.body ++
    r.tail) ++ log.exitTest

theorem journal_length (j : Commitments.Journal) : (journal j).length = j.length := by
  simp only [journal,Commitments.Journal.length,Commitments.spent,List.length_append,
    List.length_flatMap]
  rfl

theorem rows_length {β : Type} (body : List β → Observations)
    (size : ∀ xs, (body xs).length = xs.length) (log : ValidationLog InstructionObservation β) :
    (rows body log).length = log.length := by
  simp only [rows,ValidationLog.length,List.length_append,List.length_flatMap,size]
  rfl

def Trace.events : Trace → Observations
  | .screen xs => xs
  | .keys xs j => xs ++ journal j
  | .cells xs j r cs => xs ++ journal j ++ r ++ rows id cs
  | .proofs xs j r cs h pr => xs ++ journal j ++ r ++ rows id cs ++
      h ++ rows id pr

theorem Trace.count (tr : Trace) : tr.events.length = tr.length := by
  cases tr <;> simp only [Trace.events,Trace.length,List.length_append,journal_length,rows_length id (fun _ => rfl)]

#print axioms journal_length
#print axioms rows_length
#print axioms Trace.count
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
