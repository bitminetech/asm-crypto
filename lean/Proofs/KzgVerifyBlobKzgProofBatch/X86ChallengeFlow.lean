import Proofs.KzgVerifyBlobKzgProofBatch.X86DecodeCompute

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

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open Crypto.Kzg.Evaluate.X86_64 (CodeHeld)
open Dispatch (target)
open Calculate (call)
open EthLib.Cryptography.Kzg (Blob Bytes48)
local notation "Variant" => Crypto.Kzg.Challenge.X86_64.Image

def hashBase (ctx : Context) := target ctx.profile (call false) ctx.base
def evalBase (ctx : Context) := target ctx.profile (call true) ctx.base

structure LayoutRights (ctx : Context) (img : Variant) (l : Layout) (k : Val) : Prop where
  pointCode : Crypto.Kzg.VerifyImpl.X86_64.Stages.Held
    (Crypto.KzgValidateG1.X86_64.family ctx.adx (Validate.target ctx.base)) ctx.parent
  evalCode : CodeHeld ctx.adx (evalBase ctx) ctx.parent
  hash : ∀ {b c auth s}, ∀ h : Hash.Site img (hashBase ctx) l k b c auth s,
    Crypto.Kzg.Challenge.X86_64.Parent h.invoke ctx.parent
  eval : ∀ {b c auth s}, ∀ h : Evaluation.Site (evalBase ctx) l.row b c ctx.adx auth s,
    s.regs.get .rsp = k →
    (∀ p, h.invoke.scope.protected p → ctx.parent.protected p) ∧
    (∀ p, h.invoke.scope.exclusive p → ctx.parent.exclusive p)

variable {img : Variant} {l : Layout} {k : Val} {b : Blob} {c : Bytes48}
    {auth : Authority}

theorem challenge (accept : Contains child (Computing ctx))
    (grant : LayoutRights ctx img l k) (g : Rights ctx s)
    (h : Hash.Site img (hashBase ctx) l k b c auth s)
    (run : Crypto.Kzg.Challenge.X86_64.BlobRun h.invoke t e) :
    Flow ctx child s e t :=
  hash accept g (grant.hash h) run

theorem polynomial (accept : Contains child (Computing ctx))
    (grant : LayoutRights ctx img l k) (g : Rights ctx s)
    (h : Evaluation.Site (evalBase ctx) l.row b c ctx.adx auth s)
    (stack : s.regs.get .rsp = k)
    (run : Crypto.Kzg.Evaluate.X86_64.BlobRun h.invoke t e) :
    Flow ctx child s e t := by
  have rights := h.site.rights
  obtain ⟨held,own⟩ := grant.eval h stack
  refine evaluate accept g h.pc rfl ?_ ?_ run
  · exact ⟨fun p hp => held p (rights.read p hp),fun p hp => own p (rights.write p hp),
      fun p hp => held p (rights.exec p hp)⟩
  · change CodeHeld ctx.adx s.rip ctx.parent
    rw [h.pc]
    exact grant.evalCode

#print axioms challenge
#print axioms polynomial
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
