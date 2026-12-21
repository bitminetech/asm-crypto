import Proofs.KzgVerifyBlobKzgProofBatch.X86NativeFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open X86
open Crypto.Baseline (KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)



variable {ctx : Context} {s t u : Cpu} {e f : Log} {ops : Events}

open Initialize (Setup Early Launch Route first Columns)
variable {child : Extension ctx} {l : Caller.Layout} {v : Input}
attribute [local irreducible] first

def Memory (ctx : Context) (_s : Cpu) := ScopedAuthority ctx.parent ctx.auth

theorem Memory.rights (h : Memory ctx s) (start : Setup ctx l v s) : Rights ctx s :=
  ⟨h,start.rights.code⟩

structure Rejected (ctx : Context) (child : Extension ctx) (l : Caller.Layout) (v : Input)
    (s : Cpu) (ops : Events) (t : Cpu) : Prop where
  result : Early ctx l v s ops t
  flow : Flow ctx child s ops t

structure Ready (ctx : Context) (child : Extension ctx) (l : Caller.Layout) (v : Input)
    (s : Cpu) (ops : Events) : Prop where
  launched : Launch ctx l v s
  columns : Columns l v (first s)
  path : Route ctx v s ops
  flow : Flow ctx child s ops (first s)

theorem screen (a : Setup ctx l v s) (b : Setup ctx l v t)
    (left : Memory ctx s) (right : Memory ctx t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    (∃ ops u z, Rejected ctx child l v s ops u ∧ Rejected ctx child l v t ops z) ∨
    (∃ ops, Ready ctx child l v s ops ∧ Ready ctx child l v t ops) := by
  have firstRights := left.rights a
  have secondRights := right.rights b
  rcases a.pair b stack with ⟨xs,i,j,p,q⟩ | ⟨i,j,m,n,xs,p,q⟩
  · exact .inl ⟨xs,i,j,⟨p,.wrapper firstRights p.run.path⟩,⟨q,.wrapper secondRights q.run.path⟩⟩
  · exact .inr ⟨xs,⟨i,m,p,.wrapper firstRights p.1⟩,⟨j,n,q,.wrapper secondRights q.1⟩⟩

#print axioms Memory.rights
#print axioms screen
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
