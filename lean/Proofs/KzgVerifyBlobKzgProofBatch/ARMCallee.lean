import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidateRows
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecisionFlow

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
open Initial (records)

inductive Callee (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | viaDecoder {i x e y} (run : Decoder ctx env i x e y) :
      Callee ctx env i x e y
  | viaComputing {i x e y} (run : Computing ctx env i x e y) :
      Callee ctx env i x e y
  | viaAmount {i x e y} (run : Amount ctx env i x e y) :
      Callee ctx env i x e y
  | viaEncoding {i x e y} (run : Encoding ctx env i x e y) :
      Callee ctx env i x e y
  | viaRandomizing {i x e y} (run : Randomizing ctx env i x e y) :
      Callee ctx env i x e y
  | viaMultiplying {i x e y} (run : Multiplying ctx env i x e y) :
      Callee ctx env i x e y
  | viaCombining {i x e y} (run : Combining ctx env i x e y) :
      Callee ctx env i x e y
  | viaPreparing {i x e y} (run : Preparing ctx env i x e y) :
      Callee ctx env i x e y
  | viaPointWork {i x e y} (run : PointWork ctx env i x e y) :
      Callee ctx env i x e y
  | viaFlipping {i x e y} (run : Flipping ctx env i x e y) :
      Callee ctx env i x e y
  | viaChecking {i x e y} (run : Checking ctx env i x e y) :
      Callee ctx env i x e y

theorem Callee.hasDecoder : Contains (Callee ctx) (Decoder ctx) :=
  fun _ {_ _ _ _} path => .viaDecoder path

theorem Callee.hasComputing : Contains (Callee ctx) (Computing ctx) :=
  fun _ {_ _ _ _} path => .viaComputing path

theorem Callee.hasAmount : Contains (Callee ctx) (Amount ctx) :=
  fun _ {_ _ _ _} path => .viaAmount path

theorem Callee.hasEncoding : Contains (Callee ctx) (Encoding ctx) :=
  fun _ {_ _ _ _} path => .viaEncoding path

theorem Callee.hasRandomizing : Contains (Callee ctx) (Randomizing ctx) :=
  fun _ {_ _ _ _} path => .viaRandomizing path

theorem Callee.hasMultiplying : Contains (Callee ctx) (Multiplying ctx) :=
  fun _ {_ _ _ _} path => .viaMultiplying path

theorem Callee.hasCombining : Contains (Callee ctx) (Combining ctx) :=
  fun _ {_ _ _ _} path => .viaCombining path

theorem Callee.hasPreparing : Contains (Callee ctx) (Preparing ctx) :=
  fun _ {_ _ _ _} path => .viaPreparing path

theorem Callee.hasPointWork : Contains (Callee ctx) (PointWork ctx) :=
  fun _ {_ _ _ _} path => .viaPointWork path

theorem Callee.hasFlipping : Contains (Callee ctx) (Flipping ctx) :=
  fun _ {_ _ _ _} path => .viaFlipping path

theorem Callee.hasChecking : Contains (Callee ctx) (Checking ctx) :=
  fun _ {_ _ _ _} path => .viaChecking path

variable {parent : BorrowScope} {p : Validation.Context} {v : Input} {w : Buffers}
    {cfg out : Address} {rom : Rom} {time : Nat}


theorem finishBatch {tr : Decision.Trace} {a : Batch}
    (valid : w.Valid v)
    (g : Rights (records p parent) s) (exit : Success.Start (records p parent) t)
    (h : Decision.Run (records p parent) rom v w.scratch cfg out a s tr t) :
    Flow (records p parent) (Callee (records p parent)) s
      (tr.observations ++ Success.log t) (Success.cpu t) := by
  have done := decision Callee.hasMultiplying Callee.hasCombining Callee.hasPreparing
    Callee.hasPointWork Callee.hasFlipping Callee.hasChecking
    valid.ready g h
  exact done.append (.wrapper done.next exit.run)

#print axioms finishBatch
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
