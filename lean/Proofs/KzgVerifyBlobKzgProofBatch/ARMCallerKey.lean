import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerRowStart

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Records (Context Events)


open Entrance (Entry Matched Same opened)
attribute [local irreducible] cpu Entrance.cpu opened first
variable {ctx : Context} {s t u z : State} {v : Input} {e : Events}

open Crypto.BlsMillerLoop (Unchanged)
variable {l : Caller.Layout}
open Loops (Guard testState)
variable {i : Nat}
open Crypto.Kzg.VerifyBlobKzgProof.ARM64 (PointSite)


def Cursor.key (h : Cursor ctx l v s i t) (setup : Setup ctx l v s)
    (ok : (l.buffers v).Valid v) (lt : i < v.blobs.size)
    (read : PointArgs.Readable false t)
    (site : PointSite (Validate.target ctx.base)
      (PointArgs.launch false ctx.profile ctx.base (testState t))) :
    Validate.Decoder (((l.buffers v).layout v i).row.point (l.buffers v).commitments false)
      ctx.profile ctx.base (frame s).body (ok.key lt) (testState t) := by
  have facts := h.fields ok lt
  exact ⟨h.enter setup lt read,ok.point lt false,facts.1,facts.2.1,site⟩

#print axioms Cursor.key
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
