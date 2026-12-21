import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearNative
import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightFlow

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
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
variable {child : Extension ctx} {v : Input} {r : Region} {p : Bool}
    {rom : Rom} {a : Batch}

inductive Combining (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | call {i x e y} (l : Linear) (auth : Authority)
      (run : Crypto.Kzg.G1Lincomb.X86_64.Schedule ctx.adx (LinearStage.target ctx l) auth env i x e y) :
      Combining ctx env i x e y

theorem combination {l : Linear} {n : Nat} {tr : LinearStage.Trace}
    (accept : Contains child (Combining ctx)) (g : Rights ctx s)
    (h : LinearStage.Run ctx rom l r n a s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | @mk body _ site _ path =>
    have setup : Flow ctx child s (LinearStage.front ctx l s) site.cpu := by
      rw [site.atCall]
      exact .wrapper g site.start.enter.1
    have inner : Flow ctx child site.cpu body t := by
      obtain ⟨allowed,run⟩ := CombinationSchedule.execute site path
      refine ⟨path.path.keeps_platform,
    ⟨setup.next.perm,setup.next.text⟩,allowed,?_⟩
      intro env tick m same
      obtain ⟨n,way,held⟩ := run env tick m same
      exact ⟨n,.call (accept env (.call l site.resources.auth way)),held⟩
    exact setup.append inner

theorem advance {tr : LinearStage.Segment}
    (accept : Contains child (Combining ctx))
    (ready : Crypto.Kzg.BatchImages.Workspace.Ready r v.capacity v.blobs.size) (g : Rights ctx s)
    (h : LinearStage.Advance ctx rom p v r a s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | mk run next =>
    have first := combination accept g run
    have back := Flow.wrapper (child := child) first.next (next.run (run.result ready).2.2.1).1
    exact first.append back

theorem weighting {tr : Weighting.Trace}
    (mul : Contains child (Multiplying ctx)) (combine : Contains child (Combining ctx))
    (ready : Crypto.Kzg.BatchImages.Workspace.Ready r v.capacity v.blobs.size) (g : Rights ctx s)
    (h : Weighting.Run ctx rom v r a s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | mk seedRun first products second =>
    have init := seed mul g seedRun
    have one := advance combine ready init.next first
    have mid := weights mul one.next products.run
    have two := advance combine ready mid.next second
    exact ((init.append one).append mid).append two

#print axioms combination
#print axioms advance
#print axioms weighting
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
