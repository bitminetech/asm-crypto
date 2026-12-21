import Proofs.KzgVerifyBlobKzgProof.X86Ambient
import Proofs.KzgVerifyBlobKzgProofBatch.X86DecodeTransfer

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

variable {child : Extension ctx}

open Crypto.Kzg.Challenge.X86_64 (Image FullInvocation NestedHash Parent)
open Crypto.Kzg.Evaluate.X86_64 (NestedEval CodeHeld)
open Dispatch (target)
open Calculate (call)

inductive Computing (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | challenge {i x es y} (img : Crypto.Kzg.Challenge.X86_64.Image)
      (run : NestedHash img (target ctx.profile (call false) ctx.base) env i x es y) :
      Computing ctx env i x es y
  | evaluate {i x es y} (c : Crypto.Kzg.Evaluate.X86_64.Context)
      (pc : c.base = target ctx.profile (call true) ctx.base) (mode : c.adx = ctx.adx)
      (run : NestedEval c env i x es y) : Computing ctx env i x es y

theorem hash {img : Crypto.Kzg.Challenge.X86_64.Image}
    {c : FullInvocation img (target ctx.profile (call false) ctx.base)}
    (accept : Contains child (Computing ctx)) (g : Rights ctx c.cpu)
    (parent : Parent c ctx.parent) (run : Crypto.Kzg.Challenge.X86_64.BlobRun c t e) :
    Flow ctx child c.cpu e t := by
  obtain ⟨_,_,_,access⟩ := run.scheduled parent
    (Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages.inert ctx.parent) 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  refine ⟨congrArg Prod.fst run.result.platform,
    ⟨g.perm,g.text⟩,access,?_⟩
  intro env tick m same
  obtain ⟨out,path,held,_⟩ := run.scheduled parent env tick m same
  exact ⟨out,.call (accept env (.challenge img path)),held⟩

theorem evaluate {c : Crypto.Kzg.Evaluate.X86_64.Context}
    (accept : Contains child (Computing ctx)) (g : Rights ctx c.entry)
    (pc : c.base = target ctx.profile (call true) ctx.base) (mode : c.adx = ctx.adx)
    (rights : ScopedAuthority ctx.parent c.auth) (held : CodeHeld c.adx c.base ctx.parent)
    (run : Crypto.Kzg.Evaluate.X86_64.BlobRun c t e) :
    Flow ctx child c.entry e t := by
  refine ⟨run.platform,
    ⟨g.perm,g.text⟩,run.permitted rights,?_⟩
  intro env tick m same
  obtain ⟨out,path,kept⟩ := run.scheduled env rights held tick m same
  exact ⟨out,.call (accept env (.evaluate c pc mode path)),kept⟩

#print axioms hash
#print axioms evaluate
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
