import Proofs.KzgVerifyBlobKzgProofBatch.X86CallerRowStart

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Records (Context Events)


open Entrance (Entry Matched Same opened)
attribute [local irreducible] cpu Entrance.cpu opened first
variable {ctx : Context} {s t u z : Cpu} {v : Input} {e : Events}
open Crypto.X86_64 (byteView)
open Crypto.BlsMillerLoop (Unchanged)
variable {l : Caller.Layout}
open Loops (Guard testState)
variable {i : Nat}
open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)


def Cursor.key (h : Cursor ctx l v s i t) (setup : Setup ctx l v s)
    (ok : (l.buffers v).Valid v) (lt : i < v.blobs.size)
    (ready : Ready ctx.auth (testState t) (PointArgs.ops false))
    (can : canonical (Dispatch.target ctx.profile (PointArgs.call false) ctx.base) = true)
    (push : Crypto.HMACSHA256.X86_64.PermittedAccesses ctx.auth
      (execute (PointArgs.ops false) (testState t)) (Calls.call ctx.profile (PointArgs.call false))
      (Calls.callPush (testState t)))
    (site : PointSite ctx.adx (Validate.target ctx.base)
      (PointArgs.launch false ctx.profile ctx.base (testState t)) ctx.auth) :
    Validate.Decoder (((l.buffers v).layout v i).row.point (l.buffers v).commitments false)
      ctx.profile ctx.base (frame s).body (ok.key lt) ctx.adx ctx.auth (testState t) := by
  have facts := h.fields ok lt
  have atLink : PointArgs.sp (testState t) - 8#64 = (frame s).child :=
    congrArg (· - 8#64) facts.1
  refine ⟨h.enter setup lt ready can push,ok.point lt false,facts.1,facts.2.1,site,?_,?_⟩
  · rw [atLink]
    exact setup.space.linkInput .commitments setup.space.valid.commitments.inside
  · rw [atLink]
    exact setup.space.linkScratch

#print axioms Cursor.key
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
