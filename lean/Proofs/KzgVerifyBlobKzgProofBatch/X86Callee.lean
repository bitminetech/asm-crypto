import Proofs.KzgVerifyBlobKzgProofBatch.X86ValidateRows
import Proofs.KzgVerifyBlobKzgProofBatch.X86DecisionFlow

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
open Initial (records)
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

inductive Callee (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | viaDecoder {i x e y} (run : Decoder ctx env i x e y) :
      Callee ctx env i x e y
  | viaComputing {i x e y} (run : Computing ctx env i x e y) :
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

structure Links (parent : BorrowScope) (p : Validation.Context) (v : Input) (w : Buffers) : Prop where
  rows : ∀ j, j < v.blobs.size → LayoutRights (records p parent) p.image (w.layout v j) p.stack
  points : PointCode (records p parent)
  pair : PairCode (records p parent)

theorem finishBatch {tr : Decision.Trace} {a : Batch}
    (links : Links parent p v w) (valid : w.Valid v)
    (g : Rights (records p parent) s) (exit : Success.Start (records p parent) t)
    (h : Decision.Run (records p parent) rom v w.scratch cfg out a s tr t) :
    Flow (records p parent) (Callee (records p parent)) s
      (tr.observations ++ Success.log t) (Success.cpu t) := by
  have done := decision Callee.hasMultiplying Callee.hasCombining Callee.hasPreparing
    Callee.hasPointWork Callee.hasFlipping Callee.hasChecking
    links.points links.pair valid.ready g h
  exact done.append (.wrapper done.next exit.run)

#print axioms finishBatch
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
