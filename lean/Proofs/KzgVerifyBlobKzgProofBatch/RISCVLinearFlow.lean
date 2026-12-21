import Proofs.KzgG1Lincomb.RISCVPlatform
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearNative
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightFlow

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
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
variable {child : Extension ctx} {v : Input} {r : Region} {p : Bool}
    {rom : Rom} {a : Batch}

inductive Combining (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | call {i m x e n y} (l : Linear) (entry : CPU) (pc : entry.pc = LinearStage.target ctx l)
      (run : Crypto.Kzg.G1Lincomb.RISCV64.SailRun entry env.schedule i m x e n y) :
      Combining ctx env i m x (nativeEvents e) n y

theorem combination {l : Linear} {n : Nat} {tr : LinearStage.Trace}
    (accept : Contains child (Combining ctx)) (g : Rights ctx s)
    (h : LinearStage.Run ctx rom l r n a s tr t) :
    Flow ctx child s (nativeEvents tr.observations) t := by
  cases h with
  | @mk body _ site _ path =>
    have setup : Flow ctx child s (nativeEvents (LinearStage.front ctx l s)) site.cpu := by
      rw [site.atCall]
      exact .wrapper g site.start.enter.1
    have inner : Flow ctx child site.cpu (nativeEvents body) t := by
      have kept := CombinationSchedule.stable path.path
      have fixed := Crypto.Kzg.G1Lincomb.RISCV64.replay_platform _ _ _ path.path site.resources.loaded
      refine ⟨⟨fixed _ (.inl rfl),fixed _ (.inr rfl)⟩,⟨setup.next.perm.keep kept.permissions,setup.next.placed,
        setup.next.text.advance kept⟩,?_⟩
      intro env tick m x live
      obtain ⟨k,y,way,now,sys,access⟩ := CombinationSchedule.execute site path
        setup.next.perm.permissions env tick live
      exact ⟨k,y,.call (accept env (.call l site.cpu site.state.1 way)),now,sys,access⟩
    simpa only [LinearStage.Trace.observations,nativeEvents,List.map_append] using
      setup.append inner

theorem advance {tr : LinearStage.Segment}
    (accept : Contains child (Combining ctx))
    (ready : Crypto.Kzg.BatchImages.Workspace.Ready r v.capacity v.blobs.size) (g : Rights ctx s)
    (h : LinearStage.Advance ctx rom p v r a s tr t) :
    Flow ctx child s (nativeEvents tr.observations) t := by
  cases h with
  | mk run next =>
    have first := combination accept g run
    have back := Flow.wrapper (child := child) first.next (next.run (run.result ready).2.2.1).1
    simpa only [LinearStage.Segment.observations,nativeEvents,List.map_append] using
      first.append back

theorem weighting {tr : Weighting.Trace}
    (mul : Contains child (Multiplying ctx)) (combine : Contains child (Combining ctx))
    (ready : Crypto.Kzg.BatchImages.Workspace.Ready r v.capacity v.blobs.size) (g : Rights ctx s)
    (h : Weighting.Run ctx rom v r a s tr t) :
    Flow ctx child s (nativeEvents tr.observations) t := by
  cases h with
  | mk seedRun first products second =>
    have init := seed mul g seedRun
    have one := advance combine ready init.next first
    have mid := weights mul one.next products.run
    have two := advance combine ready mid.next second
    simpa only [Weighting.Trace.observations,nativeEvents,List.map_append] using
      ((init.append one).append mid).append two

#print axioms combination
#print axioms advance
#print axioms weighting
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
