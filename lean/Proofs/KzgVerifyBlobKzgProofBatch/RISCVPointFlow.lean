import Proofs.KzgVerifyImpl.RISCVFixed
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

variable {ctx : Context} {s t u : CPU} {e f : Log} {ops : Events}

open Crypto.Baseline (Region)
variable {child : Extension ctx} {r : Region} {n i : Nat} {p : Bool}

inductive PointWork (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | mul {i m x e n y s t} (pos : s.pc = (GeneratorMul.target ctx))
      (path : GeneratorMul.Path ctx s e t) (run : StagesRun env i m x (nativeEvents e) n y) :
      PointWork ctx env i m x (nativeEvents e) n y
  | add {i m x e n y s t} (p : Bool) (pos : s.pc = (PointAdd.target ctx p))
      (path : PointAdd.Path ctx p s e t) (run : StagesRun env i m x (nativeEvents e) n y) :
      PointWork ctx env i m x (nativeEvents e) n y

theorem mulPoint {tr : PointFront.Trace}
    (accept : Contains child (PointWork ctx)) (g : Rights ctx s)
    (h : PointFront.MulRun ctx r n i s tr t) :
    Flow ctx child s (nativeEvents tr.observations) t := by
  cases h with
  | @mk body _ site path _ _ =>
    have front := Flow.wrapper (child := child) g site.enter.1
    have inner : Flow ctx child site.cpu (nativeEvents body) t := by
      have access := site.site.access
      have kept := CombinationSchedule.stable path
      have fixed := Crypto.BlsG1Mul.Standard.RISCV64.replay_platform _ _ _ path access.loaded
      refine ⟨⟨fixed _ (.inl rfl),fixed _ (.inr rfl)⟩,⟨front.next.perm.keep kept.permissions,front.next.placed,
        front.next.text.advance kept⟩,?_⟩
      intro env tick m x live
      have step : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Realized env site.cpu (nativeEvents body) t :=
        .mulP front.next.perm access.loaded access.grants.executable path
      obtain ⟨n,y,way,now,sys,rights⟩ := step.run tick live
      exact ⟨n,y,.call (accept env (.mul site.site.pc path way)),now,sys,rights⟩
    simpa only [PointFront.Trace.observations,nativeEvents,List.map_append] using
      front.append inner

theorem addPoint {tr : PointFront.Trace}
    (accept : Contains child (PointWork ctx)) (g : Rights ctx s)
    (h : PointFront.SumRun ctx r n i p s tr t) :
    Flow ctx child s (nativeEvents tr.observations) t := by
  cases h with
  | @mk body _ site path _ _ =>
    have front := Flow.wrapper (child := child) g site.enter.1
    have inner : Flow ctx child site.cpu (nativeEvents body) t := by
      have code := site.site.access.placed
      have walk := Crypto.Kzg.VerifyImpl.RISCV64.Stages.addP_walk path
        (fun j => ⟨code.image j,code.exec j⟩)
      exact .walk front.next
        ⟨path.platform code _ (.inl rfl),path.platform code _ (.inr rfl)⟩ walk (fun env {_ _ _ _ _} way =>
        accept env (.add p site.site.pc path way))
    simpa only [PointFront.Trace.observations,nativeEvents,List.map_append] using
      front.append inner

#print axioms mulPoint
#print axioms addPoint
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
