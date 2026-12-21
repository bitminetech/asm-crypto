import Proofs.KzgVerifyBlobKzgProofBatch.X86ValidationFlow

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

variable {child : Extension ctx} {body : Events}

def Contains {ctx : Context} (child piece : Extension ctx) :=
  ∀ (env : Environment ctx.parent) {i x e y}, piece env i x e y → child env i x e y

open Crypto.Kzg.VerifyImpl.X86_64.Stages (Held)

theorem basic (h : LinkedReplay (PointArgs.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s e t) :
    LinkedReplay (code ctx) ctx.auth s e t := by
  induction h with
  | nil => exact .nil _
  | step live fetch form obs grants _ ih => exact .step (r := ()) live fetch (.basic form) obs grants ih

#print axioms basic

theorem Flow.linked {α : Type} {images : Crypto.X86_64.Linked.Family α} {auth : Authority}
    (g : Rights ctx s) (path : LinkedReplay images auth s e t)
    (small : ScopedAuthority ctx.parent auth) (text : Held images ctx.parent)
    (accept : ∀ env {i x y}, LinkedSchedule images auth env i x e y → child env i x e y) :
    Flow ctx child s e t := by
  refine ⟨platform path,
    ⟨g.perm,g.text⟩,path.borrowed_accesses small,?_⟩
  intro env tick m same
  obtain ⟨n,way,held⟩ := path.scheduled env small text tick m same
  exact ⟨n,.call (accept env way),held⟩

inductive Decoder (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | point {i x e y} (entry : Cpu)
      (run : LinkedSchedule (Crypto.KzgValidateG1.X86_64.family ctx.adx (Validate.target ctx.base))
        (Crypto.KzgValidateG1.X86_64.authority ctx.adx (Validate.target ctx.base) entry ctx.auth) env i x e y) :
      Decoder ctx env i x e y
  | parser {i x e y} (entry : Cpu) (run : LinkedSchedule (Crypto.Kzg.BlobToPoly.X86_64.family (Parse.target ctx.base))
      (Parse.parserAuthority (Parse.target ctx.base) entry ctx.auth) env i x e y) : Decoder ctx env i x e y

theorem parse {r : BlobRow} (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (h : Parse.Stage r ctx.profile ctx.base ctx.adx ctx.auth s ops body t) :
    Flow ctx child s (ops ++ body) t := by
  have front := Flow.wrapper (child := child) g h.prepare
  have text : Held (Crypto.Kzg.BlobToPoly.X86_64.family (Parse.target ctx.base)) ctx.parent :=
    fun j k hk => g.perm.exec _ (h.site.codeExec j k hk).2.1
  exact front.append (.linked front.next h.parser.path (Parse.parserRights g.perm) text (fun env {i x y} run => accept env (.parser _ run)))

theorem point {r : PointRow} (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (text : Held (Crypto.KzgValidateG1.X86_64.family ctx.adx (Validate.target ctx.base)) ctx.parent)
    (h : Validate.Stage r ctx.profile ctx.base ctx.adx ctx.auth s ops body t) :
    Flow ctx child s (ops ++ body) t := by
  cases h with
  | call start _ _ _ segment =>
    have front := Flow.wrapper (child := child) g (basic (ctx := ctx) segment.prefixRun)
    have small : ScopedAuthority ctx.parent (Crypto.KzgValidateG1.X86_64.authority ctx.adx
        (Validate.target ctx.base) (PointArgs.launch r.proof ctx.profile ctx.base s) ctx.auth) :=
      ⟨fun q z => g.perm.read q z.1,fun q z => g.perm.write q z.1,fun q z => g.perm.exec q z.1⟩
    exact front.append (.linked front.next segment.callRun small text
      (fun env {i x y} run => accept env (.point _ run)))

#print axioms point
#print axioms Flow.linked
#print axioms parse
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
