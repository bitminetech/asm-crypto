import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcRegisters

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event linear)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.CellChallenge.X86_64 (Form observes supported supported_form eventsFor Ready word_linear)
open Crypto.ChaCha20.X86_64 (execute)

open Block (family replay_sequence)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)

open EthLib.Cryptography.Kzg (Blob Bytes48 computeChallenge)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Data)



open Crypto.Kzg.BlobToPoly.X86_64 (inputVector)

variable {l : Layout} {p : Placement} {base k : BitVec 64} {b : Blob} {c : Bytes48}
    {s decoded parsed hashed t : Cpu} {first args body logHash : List (Crypto.X86_64.Event)} {point : List (Crypto.X86_64.Event)} {adx : Bool} {auth hashAuth evaluation : Authority}
    {img : Challenge.X86_64.Image}

theorem Prepared.preserves (h : Prepared img l p base k b c adx auth hashAuth evaluation s decoded parsed hashed first point args body logHash)
    {es} (run : Evaluate.X86_64.BlobRun h.eval.invoke.invoke t es)
    : Preserves s t := by
  have point := h.before.commitment.point.preserves
  have parser := ((point.trans (Preserves.next .commitment base _)).trans
    h.before.parse.preserves).trans (Preserves.next .parse base _)
  have hash := (Calculate.preserves false p base (Reject.next .parse base parsed) h.challenge.start.live).trans
    (Preserves.saved h.run.result.saved)
  have evalRun := (Calculate.preserves true p base hashed h.start.live).trans
    (Preserves.saved run.result.saved)
  exact (parser.trans hash).trans evalRun

#print axioms Prepared.preserves
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : Cpu}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : Cpu} {env : Records.Context}


theorem test_preserves {n : Nat}
    (g : Guard .validate ctx.profile ctx.base i n ctx.adx ctx.auth s) :
    Preserves s (testState s) := by
  rw [testState,Loops.branch _ _ g.live g.canonicalPC]
  constructor <;> rfl

theorem Turn.preserves (h : Turn ctx v w i s row u check) : Preserves s u := by
  apply (test_preserves (ctx := ctx) h.guard).trans
  cases h.body with
  | commitment run _ _ => exact run.preserves
  | parse start _ run _ _ =>
    exact (start.point.preserves.trans (Preserves.next .commitment _ _)).trans run.preserves
  | proofPoint prep _ calculation run _ =>
    exact (prep.preserves calculation).trans run.preserves

#print axioms test_preserves
#print axioms Turn.preserves
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
