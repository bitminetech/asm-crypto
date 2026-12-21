import Proofs.KzgVerifyImpl.ARMAmbient
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearFlow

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
open Crypto.Kzg.G1Fft.ARM64.Session.Canonical (Serial)

variable {child : Extension ctx} {r : Region} {n i : Nat}

inductive Preparing (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | neg {i x e y} (run : FramedSchedule (fun _ : Unit => Crypto.KzgFrNeg.ARM64.image (Negate.target ctx))
      env modelStep (modelEnvironment env) i x e y) : Preparing ctx env i x e y
  | canon {i x e y} (run : FramedSchedule (Crypto.Kzg.FrCanonical.ARM64.imageAt (Canonical.target ctx))
      env modelStep (modelEnvironment env) i x e y) : Preparing ctx env i x e y

theorem negateScalar (accept : Contains child (Preparing ctx)) (g : Rights ctx s)
    (run : Negate.Path ctx s ops) :
    Flow ctx child s ops (Negate.out s) := by
  have path := Crypto.ARM64.Linked.replay_linked
    (imageAt := fun _ : Unit => Crypto.KzgFrNeg.ARM64.image (Negate.target ctx)) (routine := ())
    (ops := Crypto.KzgFrNeg.ARM64.program) run
    (Crypto.Poly1305.ARM64.checkStraightLine_permitted Crypto.KzgFrNeg.ARM64.image_decodes)
  exact .linked g (.frame (Crypto.KzgFrNeg.ARM64.frame _) (by decide)) path (fun env {_ _ _} way => accept env (.neg way))

theorem canonicalScalar {v : Crypto.Kzg.FrCanonical.ARM64.Invocation (Canonical.target ctx)}
    (accept : Contains child (Preparing ctx)) (g : Rights ctx v.cpu)
    (run : Serial v ops t) :
    Flow ctx child v.cpu ops t := by
  obtain ⟨_,_,_,path,rfl,rfl⟩ := run.path
  exact .linked g (Crypto.Kzg.VerifyImpl.ARM64.Stages.canonical_fixed v) path.linked (fun env {_ _ _} way => accept env (.canon way))

theorem prepareDifference {tr : Delta.PrepTrace} (accept : Contains child (Preparing ctx))
    (g : Rights ctx s) (h : Delta.Prepare ctx r n i s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | @mk e f _ _ setup ready negRun _ canonRun =>
    have front := Flow.wrapper (child := child) g setup.first.enter.1
    have one : Flow ctx child setup.first.cpu e setup.mid := by
      rw [setup.returned]
      exact negateScalar accept front.next negRun
    have mid := Flow.wrapper (child := child) one.next setup.second.enter.1
    have two := canonicalScalar (v := setup.second.site.child ready) accept mid.next canonRun
    exact ((front.append one).append mid).append two

#print axioms negateScalar
#print axioms canonicalScalar
#print axioms prepareDifference
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
