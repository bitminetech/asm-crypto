import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearNative
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightFlow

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

open Crypto.Baseline (Region)
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
variable {child : Extension ctx} {v : Input} {r : Region} {p : Bool}
    {rom : Rom} {a : Batch}

inductive Combining (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | call {i x e y} (l : Linear)
      (run : FramedSchedule (Crypto.Kzg.G1Lincomb.ARM64.programs (LinearStage.target ctx l))
        env modelStep (modelEnvironment env) i x e y) : Combining ctx env i x e y

open Crypto.Kzg.G1Lincomb.ARM64 (programs main_walk scalar_walk)

theorem combinationFixed {base : Address} (path : LinkedExecution (programs base) s ops t) :
    Crypto.Kzg.VerifyImpl.ARM64.Stages.Fixed true s t := by
  induction path with
  | nil => exact ⟨rfl,Crypto.BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩
  | @step state _ op routine trace allowed running declared loaded rest later =>
    apply Crypto.Kzg.VerifyImpl.ARM64.Stages.Fixed.trans _ later
    cases routine with
    | main =>
      exact .frame (main_walk (base := base)
        (.step (routine := ()) allowed running declared loaded (.nil _ rest.first_running))).2 (by decide)
    | scalar i =>
      exact .frame (scalar_walk (base := base)
        (.step (routine := i) allowed running declared loaded (.nil _ rest.first_running))).2 (by decide)
    | add i =>
      exact .frame (Crypto.BlsG1Add.Standard.ARM64.family_platform
        (base := Crypto.Kzg.G1Lincomb.ARM64.receiver base .sum)
        (.step (routine := i) allowed running declared loaded (.nil _ rest.first_running))) (by decide)

#print axioms combinationFixed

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
      exact .linked setup.next (combinationFixed path.path) (CombinationSchedule.execute site path)
        (fun env {_ _ _} way => accept env (.call l way))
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
    have init := seed mul ready g seedRun
    have one := advance combine ready init.next first
    have mid := weights mul one.next products.run
    have two := advance combine ready mid.next second
    exact ((init.append one).append mid).append two

#print axioms combination
#print axioms advance
#print axioms weighting
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
