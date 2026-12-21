import Proofs.KzgVerifyBlobKzgProofBatch.ARMNativeFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)

local notation "Machine" => Crypto.ARM64.CallFrame.State


variable {ctx : Context} {s t u : State} {e f : Log} {ops : Events}

open Initialize (Setup Early Launch Route first Columns)
variable {child : Extension ctx} {l : Caller.Layout} {v : Input}
attribute [local irreducible] first

def Memory (ctx : Context) (s : State) := ScopedPermissions ctx.parent s.mem

theorem Memory.rights (h : Memory ctx s) (_start : Setup ctx l v s) : Rights ctx s :=
  ⟨h⟩

structure Rejected (ctx : Context) (child : Extension ctx) (l : Caller.Layout) (v : Input)
    (s : State) (ops : Events) (t : State) : Prop where
  result : Early ctx l v s ops t
  flow : Flow ctx child s ops t

structure Ready (ctx : Context) (child : Extension ctx) (l : Caller.Layout) (v : Input)
    (s : State) (ops : Events) : Prop where
  launched : Launch ctx l v s
  columns : Columns l v (first s)
  path : Route ctx v s ops
  flow : Flow ctx child s ops (first s)

theorem screen (a : Setup ctx l v s) (b : Setup ctx l v t)
    (left : Memory ctx s) (right : Memory ctx t)
    (stack : s.sp = t.sp) (link : s.readReg64 .lr = t.readReg64 .lr) :
    (∃ ops u z, Rejected ctx child l v s ops u ∧ Rejected ctx child l v t ops z) ∨
    (∃ ops, Ready ctx child l v s ops ∧ Ready ctx child l v t ops) := by
  have firstRights := left.rights a
  have secondRights := right.rights b
  rcases a.pair b stack link with ⟨xs,i,j,p,q⟩ | ⟨i,j,m,n,xs,p,q⟩
  · exact .inl ⟨xs,i,j,⟨p,.wrapper firstRights p.run.path⟩,⟨q,.wrapper secondRights q.run.path⟩⟩
  · exact .inr ⟨xs,⟨i,m,p,.wrapper firstRights p.1⟩,⟨j,n,q,.wrapper secondRights q.1⟩⟩

#print axioms Memory.rights
#print axioms screen
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
