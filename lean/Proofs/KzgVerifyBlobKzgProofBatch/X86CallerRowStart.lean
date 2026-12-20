import Proofs.KzgVerifyBlobKzgProofBatch.X86CallerRows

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

structure Cursor (ctx : Context) (l : Caller.Layout) (v : Input) (s : Cpu) (i : Nat) (t : Cpu) : Prop where
  positions : Positions l v t
  stack : t.regs.get .rsp = (frame s).body
  inputs : Caller.Contents l v (byteView t.mem)
  guard : Loops.Guard .validate ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth t

theorem Launch.cursor (h : Launch ctx l v s) : Cursor ctx l v s 0 (first s) :=
  ⟨h.args,h.stack,h.data,h.guard⟩

theorem Cursor.enter (h : Cursor ctx l v s i t) (setup : Setup ctx l v s)
    (lt : i < v.blobs.size) (ready : Ready ctx.auth (testState t) (PointArgs.ops false))
    (can : canonical (Dispatch.target ctx.profile (PointArgs.call false) ctx.base) = true)
    (push : Crypto.HMACSHA256.X86_64.PermittedAccesses ctx.auth
      (execute (PointArgs.ops false) (testState t)) (Calls.call ctx.profile (PointArgs.call false))
      (Calls.callPush (testState t))) :
    Validate.Start (((l.buffers v).layout v i).row.point (l.buffers v).commitments false) ctx.profile ctx.base ctx.adx ctx.auth (testState t) := by
  have space := setup.pointFrame (i := i) false
  have pointer : (frame s).child = t.regs.get .rsp - 8#64 := by
    rw [h.stack]
    rfl
  rw [pointer] at space
  exact h.guard.first (r := ((l.buffers v).layout v i).row) (l.buffers v).commitments
    lt h.positions.keys h.positions.cg space ready can push

theorem Cursor.fields (h : Cursor ctx l v s i t)
    (ok : (l.buffers v).Valid v) (lt : i < v.blobs.size) :
    (testState t).regs.get .rsp = (frame s).body ∧
    (((l.buffers v).layout v i).row.point (l.buffers v).commitments false).read (byteView (testState t).mem) = ok.key lt ∧
    Caller.Contents l v (byteView (testState t).mem) := by
  refine ⟨h.guard.state.2.1.trans h.stack,?_⟩
  unfold testState
  rw [h.guard.state.2.2.1]
  exact ⟨(h.inputs.row ok lt).2.1,h.inputs⟩

#print axioms Launch.cursor
#print axioms Cursor.enter
#print axioms Cursor.fields
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
