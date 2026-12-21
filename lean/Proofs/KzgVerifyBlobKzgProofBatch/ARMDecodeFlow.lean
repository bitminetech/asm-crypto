import Proofs.KzgValidateG1.ARMPlatform
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationFlow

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

variable {child : Extension ctx} {body : Events}

def Contains {ctx : Context} (child piece : Extension ctx) :=
  ∀ (env : BorrowEnvironment ctx.parent (fun _ => True)) {i x e y}, piece env i x e y → child env i x e y

theorem Flow.linked {α : Type} {images : α → Arm64.Program}
    (g : Rights ctx s) (fixed : Crypto.Kzg.VerifyImpl.ARM64.Stages.Fixed true s t)
    (path : LinkedExecution images s e t)
    (accept : ∀ env {i x y}, FramedSchedule images env modelStep (modelEnvironment env) i x e y →
      child env i x e y) :
    Flow ctx child s e t := by
  have access := path.borrowed_accesses g.perm
  refine ⟨(fun _ => fixed),⟨g.perm.transport path.keeps_permissions⟩,access,?_⟩
  intro env fp tick x cpu mem
  obtain ⟨y,way,regs,cells⟩ := path.scheduled_owned env access tick x cpu mem
  exact ⟨y,.call (accept env (lift_schedule way fp)),regs,cells⟩

inductive Decoder (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | point {i x e y} (run : FramedSchedule (Crypto.KzgValidateG1.ARM64.imageAt (Validate.target ctx.base))
      env modelStep (modelEnvironment env) i x e y) : Decoder ctx env i x e y
  | parser {i x e y} (run : FramedSchedule (Crypto.Kzg.BlobToPoly.ARM64.imageAt (Parse.target ctx.base))
      env modelStep (modelEnvironment env) i x e y) : Decoder ctx env i x e y

theorem parse {r : BlobRow} (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (h : Parse.Stage r ctx.profile ctx.base s ops body t) :
    Flow ctx child s (ops ++ body) t := by
  have front := Flow.wrapper (child := child) g h.prepare
  exact front.append (.linked front.next (.abi h.parser.abi) h.parser.path (fun env {i x y} run => accept env (.parser run)))

theorem point {r : PointRow} (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (h : Validate.Stage r ctx.profile ctx.base s ops body t) :
    Flow ctx child s (ops ++ body) t := by
  cases h with
  | call start segment =>
    have front := Flow.wrapper (child := child) g segment.prefixRun
    exact front.append (.linked front.next
      (.frame (Crypto.KzgValidateG1.ARM64.path_platform segment.callRun) (by decide)) segment.callRun (fun env {i x y} run => accept env (.point run)))

#print axioms point
#print axioms Flow.linked
#print axioms parse
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
