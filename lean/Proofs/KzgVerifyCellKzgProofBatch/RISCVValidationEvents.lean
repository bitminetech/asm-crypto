import Proofs.KzgVerifyCellKzgProofBatch.RISCVValidationContinue

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput Path)
open Entrance.Rows (Counter)
open Crypto.RISCV64 (CPU)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.RISCV64 (Access)

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

abbrev Observations := BlsPairingCheck.RISCV64.Trace

def journal (j : Commitments.Journal) : Observations :=
  j.rounds.flatMap (fun r => nativeEvents r.test ++ nativeEvents r.args ++ r.body.map Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point.row ++
    nativeEvents r.tail) ++ nativeEvents j.exitLog

def rows {β : Type} (body : List β → Observations) (log : ValidationLog (List Access) β) : Observations :=
  log.rows.flatMap (fun r => nativeEvents r.test ++ nativeEvents r.args ++ body r.body ++
    nativeEvents r.tail) ++ nativeEvents log.exitTest

theorem journal_length (j : Commitments.Journal) : (journal j).length = j.length := by
  simp only [journal,Commitments.Journal.length,Commitments.spent,List.length_append,
    List.length_flatMap,nativeEvents,List.length_map]
  rfl

theorem rows_length {β : Type} (body : List β → Observations)
    (size : ∀ xs, (body xs).length = xs.length) (log : ValidationLog (List Access) β) :
    (rows body log).length = log.length := by
  simp only [rows,ValidationLog.length,List.length_append,List.length_flatMap,nativeEvents,List.length_map,size]
  rfl

def Trace.events : Trace → Observations
  | .screen xs => nativeEvents xs
  | .keys xs j => nativeEvents xs ++ journal j
  | .cells xs j r cs => nativeEvents xs ++ journal j ++ nativeEvents r ++ rows nativeEvents cs
  | .proofs xs j r cs h pr => nativeEvents xs ++ journal j ++ nativeEvents r ++ rows nativeEvents cs ++
      nativeEvents h ++ rows (fun ys => ys.map Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point.row) pr

theorem Trace.count (tr : Trace) : tr.events.length = tr.length := by
  have first : ∀ xs, (nativeEvents xs).length = xs.length := by simp [nativeEvents]
  have second : ∀ xs : List Crypto.KzgValidateG1.RISCV64.Event, (xs.map Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point.row).length = xs.length := by simp
  cases tr <;> simp only [Trace.events,Trace.length,List.length_append,journal_length,
    rows_length _ first,rows_length _ second,first]

#print axioms journal_length
#print axioms rows_length
#print axioms Trace.count
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validation
