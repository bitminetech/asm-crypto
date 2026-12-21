import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceFlow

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
variable {child : Extension ctx} {r : Region} {v : Input} {cfg out : Address}

inductive Flipping (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | neg {i x e y} (run : FramedSchedule (Crypto.BlsG2Neg.ARM64.linkedImage (Flip.target ctx))
      env modelStep (modelEnvironment env) i x e y) : Flipping ctx env i x e y


theorem flipRun (accept : Contains child (Flipping ctx)) (g : Rights ctx s)
    (run : Flip.Run ctx v r cfg s ops t) : Flow ctx child s ops t := by
  cases run with
  | mk site ready settings serial frame actual =>
    have f := frame.result.platform
    exact .linked g ⟨f.2.2.2,Crypto.BlsXmd.ARM64.vector_registers f.1,
      fun _ => f.1,f.2.1,f.2.2.1⟩ actual (fun env {_ _ _} way => accept env (.neg way))

theorem flipEntry {tr : Flip.Trace} (accept : Contains child (Flipping ctx)) (g : Rights ctx s)
    (h : Flip.Enter ctx v r cfg out s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | mk site run =>
    have front := Flow.wrapper (child := child) g site.enter.1
    exact front.append (flipRun accept front.next run)

#print axioms flipRun
#print axioms flipEntry
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
