import Proofs.KzgVerifyBlobKzgProofBatch.X86DeltaFlow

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

open Crypto.Baseline (Region)
variable {child : Extension ctx} {r : Region} {n i : Nat} {p : Bool}

open Crypto.Kzg.VerifyImpl.X86_64.Stages (Held)

structure PointCode (ctx : Context) : Prop where
  mulADX : ctx.adx = true → Held (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (GeneratorMul.target ctx)) ctx.parent
  mulScalar : ¬ ctx.adx = true → Held (Crypto.BlsG1Mul.Standard.X86_64.family (GeneratorMul.target ctx)) ctx.parent
  addADX : ∀ p, ctx.adx = true → Held (Crypto.BlsG1Add.Standard.X86_64.ADX.family (PointAdd.target ctx p)) ctx.parent
  addScalar : ∀ p, ¬ ctx.adx = true → Held (Crypto.BlsG1Add.Standard.X86_64.family (PointAdd.target ctx p)) ctx.parent

inductive PointWork (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | copy {i x e y} (run : LinkedSchedule (Transport.family ctx) ctx.auth env i x e y) :
      PointWork ctx env i x e y
  | mulADX {i x e y} (speed : ctx.adx = true)
      (run : LinkedSchedule (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (GeneratorMul.target ctx)) ctx.auth env i x e y) :
      PointWork ctx env i x e y
  | mulScalar {i x e y} (speed : ¬ ctx.adx = true)
      (run : LinkedSchedule (Crypto.BlsG1Mul.Standard.X86_64.family (GeneratorMul.target ctx)) ctx.auth env i x e y) :
      PointWork ctx env i x e y
  | addADX {i x e y} (p : Bool) (speed : ctx.adx = true)
      (run : LinkedSchedule (Crypto.BlsG1Add.Standard.X86_64.ADX.family (PointAdd.target ctx p)) ctx.auth env i x e y) :
      PointWork ctx env i x e y
  | addScalar {i x e y} (p : Bool) (speed : ¬ ctx.adx = true)
      (run : LinkedSchedule (Crypto.BlsG1Add.Standard.X86_64.family (PointAdd.target ctx p)) ctx.auth env i x e y) :
      PointWork ctx env i x e y

theorem mulPoint {tr : PointFront.Trace}
    (accept : Contains child (PointWork ctx)) (code : PointCode ctx) (g : Rights ctx s)
    (h : PointFront.MulRun ctx r n i s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | @mk body _ site path _ _ =>
    have front := Flow.wrapper (child := child) g site.enter.1
    have inner : Flow ctx child site.cpu body t := by
      unfold GeneratorMul.Path at path
      split at path <;> rename_i speed
      · exact .linked front.next path front.next.perm (code.mulADX speed)
          (fun env {_ _ _} way => accept env (.mulADX speed way))
      · exact .linked front.next path front.next.perm (code.mulScalar speed)
          (fun env {_ _ _} way => accept env (.mulScalar speed way))
    exact front.append inner

theorem addPoint {tr : PointFront.Trace}
    (accept : Contains child (PointWork ctx)) (code : PointCode ctx) (g : Rights ctx s)
    (h : PointFront.SumRun ctx r n i p s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | @mk body _ site path _ _ =>
    have front := Flow.wrapper (child := child) g site.enter.1
    have inner : Flow ctx child site.cpu body t := by
      unfold PointAdd.Path at path
      split at path <;> rename_i speed
      · exact .linked front.next path front.next.perm (code.addADX p speed)
          (fun env {_ _ _} way => accept env (.addADX p speed way))
      · exact .linked front.next path front.next.perm (code.addScalar p speed)
          (fun env {_ _ _} way => accept env (.addScalar p speed way))
    exact front.append inner

#print axioms mulPoint
#print axioms addPoint
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
