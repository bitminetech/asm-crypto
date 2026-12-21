import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaFlow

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
variable {child : Extension ctx} {r : Region} {n i : Nat} {p : Bool}

inductive PointWork (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | mul {i x e y} (run : FramedSchedule
      (Crypto.Kzg.G1Fft.ARM64.Session.Multiply.programs (GeneratorMul.target ctx))
      env modelStep (modelEnvironment env) i x e y) : PointWork ctx env i x e y
  | add {i x e y} (p : Bool) (run : FramedSchedule
      (fun j : Crypto.BlsG1Add.Standard.ARM64.Image => j.program (PointAdd.target ctx p))
      env modelStep (modelEnvironment env) i x e y) : PointWork ctx env i x e y

theorem mulPoint {tr : PointFront.Trace}
    (accept : Contains child (PointWork ctx)) (g : Rights ctx s)
    (h : PointFront.MulRun ctx r n i s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | @mk body _ site path _ _ =>
    have front := Flow.wrapper (child := child) g site.enter.1
    have inner : Flow ctx child site.cpu body t := by
      exact .linked front.next (.frame (Crypto.BlsG1Mul.ARM64.Standard.family_platform path) (by decide))
        (Crypto.Kzg.G1Fft.ARM64.Session.Multiply.arm_path path)
        (fun env {_ _ _} way => accept env (.mul way))
    exact front.append inner

theorem addPoint {tr : PointFront.Trace}
    (accept : Contains child (PointWork ctx)) (g : Rights ctx s)
    (h : PointFront.SumRun ctx r n i p s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | @mk body _ site path _ _ =>
    have front := Flow.wrapper (child := child) g site.enter.1
    have inner : Flow ctx child site.cpu body t := by
      exact .linked front.next (.frame (Crypto.BlsG1Add.Standard.ARM64.family_platform path)
        (by decide)) path
        (fun env {_ _ _} way => accept env (.add p way))
    exact front.append inner

#print axioms mulPoint
#print axioms addPoint
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
