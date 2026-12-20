import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerRows

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Dispatch (Placement)

open Reject (lower)

open Records (Context Events)


open Entrance (Entry Matched Same opened)
attribute [local irreducible] cpu Entrance.cpu opened first
variable {ctx : Context} {s t u z : CPU} {v : Input} {e : Events}

open Crypto.BlsMillerLoop (Unchanged)
variable {l : Caller.Layout}
open Loops (Guard testState)
variable {i : Nat}

structure Cursor (ctx : Context) (l : Caller.Layout) (v : Input) (s : CPU) (i : Nat) (t : CPU) : Prop where
  positions : Positions l v t
  stack : t.reg 2 = (frame s).body
  inputs : Caller.Contents l v t.mem
  guard : Loops.Guard .validate ctx.profile ctx.base i v.blobs.size t

theorem Launch.cursor (h : Launch ctx l v s) : Cursor ctx l v s 0 (first s) :=
  ⟨h.args,h.stack,h.data,h.guard⟩

theorem Cursor.enter (h : Cursor ctx l v s i t) (setup : Setup ctx l v s)
    (lt : i < v.blobs.size) :
    Validate.Start (((l.buffers v).layout v i).row.point (l.buffers v).commitments false) ctx.profile ctx.base (testState t) := by
  have space := setup.pointFrame (i := i) false
  have pointer : (frame s).child = t.reg 2 := by
    rw [h.stack]
    simp [Crypto.BlsMillerLoop.Stack.child,frame]
  rw [pointer] at space
  exact h.guard.first (r := ((l.buffers v).layout v i).row) (l.buffers v).commitments
    lt h.positions.keys h.positions.cg space

theorem Cursor.fields (h : Cursor ctx l v s i t)
    (ok : (l.buffers v).Valid v) (lt : i < v.blobs.size) :
    (testState t).reg 2 = (frame s).body ∧
    (((l.buffers v).layout v i).row.point (l.buffers v).commitments false).read (testState t).mem = ok.key lt ∧
    Caller.Contents l v (testState t).mem := by
  refine ⟨h.guard.state.2.1.trans h.stack,?_⟩
  unfold testState
  rw [h.guard.state.2.2.1]
  exact ⟨(h.inputs.row ok lt).2.1,h.inputs⟩

#print axioms Launch.cursor
#print axioms Cursor.enter
#print axioms Cursor.fields
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
