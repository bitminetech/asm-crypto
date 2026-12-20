import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcEffect
import Proofs.KzgVerifyBlobKzgProofBatch.X86ParseEffect
import Proofs.KzgVerifyBlobKzgProofBatch.X86ValidationStack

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
variable {caller : Caller.Layout} {v : Input} {frame : Crypto.BlsMillerLoop.Stack}

theorem Prepared.effect (h : Prepared img l p base k b c adx auth hashAuth evaluation s decoded parsed hashed first point args body logHash)
    {es} (run : Evaluate.X86_64.BlobRun h.eval.invoke.invoke t es)
    (space : Caller.Space caller v frame) (scratch : l.row.scratch = caller.scratch v)
    (hashFits : 568 ≤ frame.depth) (evalFits : 520 ≤ frame.depth)
    (stack : k = frame.child) (len : frame.link = 8) :
    Caller.Effect caller v frame (Crypto.X86_64.byteView (Reject.next .parse base parsed).mem)
      (Crypto.X86_64.byteView t.mem) := by
  have one := h.challenge.start.effect space scratch (h.challenge.stack.trans stack) len
  have two := h.challenge.invoke.effect h.run space scratch hashFits stack
  have three := h.start.effect space scratch (h.stack.trans stack) len
  have four := h.eval.invoke.effect run space scratch evalFits (h.eval.stack_eq.trans stack)
  exact (one.trans two).trans (three.trans four)

theorem Prepared.returnStack (h : Prepared img l p base k b c adx auth hashAuth evaluation s decoded parsed hashed first point args body logHash)
    {es} (run : Evaluate.X86_64.BlobRun h.eval.invoke.invoke t es)
    (pointer : k = frame.child) :
    t.regs.get .rsp - 8#64 = frame.child := by
  have eq := run.result.stack.trans (congrArg (· + 8#64) h.eval.stack_eq)
  rw [eq,BitVec.add_sub_cancel]
  exact pointer

#print axioms Prepared.effect
#print axioms Prepared.returnStack
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
