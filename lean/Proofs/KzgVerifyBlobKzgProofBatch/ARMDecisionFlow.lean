import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketFlow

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
variable {child : Extension ctx} {r : Region} {v : Input} {cfg out : Address}


inductive Checking (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | check {i x e y} (run : FramedSchedule (Crypto.BlsPairingCheck.ARM64.programAt (PacketFront.target ctx .check))
      env modelStep (modelEnvironment env) i x e y) : Checking ctx env i x e y

theorem pairing {tr : Pairing.Trace} (accept : Contains child (Checking ctx))
    (g : Rights ctx s) (h : Pairing.Run ctx r cfg out s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | @mk body _ site path effect _ =>
    have front := Flow.wrapper (child := child) g site.enter.1
    have inner : Flow ctx child site.cpu body t := by
      rw [site.enter.2.1] at path
      exact .linked front.next (.abi effect.abi) path (fun env {_ _ _} way => accept env (.check way))
    exact front.append inner

theorem decision {tr : Decision.Trace} {a : Batch} {rom : Rom}
    (mul : Contains child (Multiplying ctx)) (combine : Contains child (Combining ctx))
    (prep : Contains child (Preparing ctx)) (point : Contains child (PointWork ctx))
    (flip : Contains child (Flipping ctx)) (check : Contains child (Checking ctx))
    (ready : Crypto.Kzg.BatchImages.Workspace.Ready r v.capacity v.blobs.size)
    (g : Rights ctx s) (h : Decision.Run ctx rom v r cfg out a s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | mk sums build last =>
    have first := accumulate mul combine prep point ready g sums
    have mid := packet flip point first.next build
    exact (first.append mid).append (pairing check mid.next last)

#print axioms pairing
#print axioms decision
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
