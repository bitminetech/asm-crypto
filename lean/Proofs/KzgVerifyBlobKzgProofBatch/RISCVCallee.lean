import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoopVisit
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecisionFlow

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
open Initial (records)

inductive Callee (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | viaDecoder {i m x e n y} (run : Decoder ctx env i m x e n y) :
      Callee ctx env i m x e n y
  | viaComputing {i m x e n y} (run : Computing ctx env i m x e n y) :
      Callee ctx env i m x e n y
  | viaEncoding {i m x e n y} (run : Encoding ctx env i m x e n y) :
      Callee ctx env i m x e n y
  | viaRandomizing {i m x e n y} (run : Randomizing ctx env i m x e n y) :
      Callee ctx env i m x e n y
  | viaMultiplying {i m x e n y} (run : Multiplying ctx env i m x e n y) :
      Callee ctx env i m x e n y
  | viaCombining {i m x e n y} (run : Combining ctx env i m x e n y) :
      Callee ctx env i m x e n y
  | viaPreparing {i m x e n y} (run : Preparing ctx env i m x e n y) :
      Callee ctx env i m x e n y
  | viaPointWork {i m x e n y} (run : PointWork ctx env i m x e n y) :
      Callee ctx env i m x e n y
  | viaFlipping {i m x e n y} (run : Flipping ctx env i m x e n y) :
      Callee ctx env i m x e n y
  | viaChecking {i m x e n y} (run : Checking ctx env i m x e n y) :
      Callee ctx env i m x e n y

theorem Callee.hasDecoder : Contains (Callee ctx) (Decoder ctx) :=
  fun _ {_ _ _ _ _ _} path => .viaDecoder path

theorem Callee.hasComputing : Contains (Callee ctx) (Computing ctx) :=
  fun _ {_ _ _ _ _ _} path => .viaComputing path

theorem Callee.hasEncoding : Contains (Callee ctx) (Encoding ctx) :=
  fun _ {_ _ _ _ _ _} path => .viaEncoding path

theorem Callee.hasRandomizing : Contains (Callee ctx) (Randomizing ctx) :=
  fun _ {_ _ _ _ _ _} path => .viaRandomizing path

theorem Callee.hasMultiplying : Contains (Callee ctx) (Multiplying ctx) :=
  fun _ {_ _ _ _ _ _} path => .viaMultiplying path

theorem Callee.hasCombining : Contains (Callee ctx) (Combining ctx) :=
  fun _ {_ _ _ _ _ _} path => .viaCombining path

theorem Callee.hasPreparing : Contains (Callee ctx) (Preparing ctx) :=
  fun _ {_ _ _ _ _ _} path => .viaPreparing path

theorem Callee.hasPointWork : Contains (Callee ctx) (PointWork ctx) :=
  fun _ {_ _ _ _ _ _} path => .viaPointWork path

theorem Callee.hasFlipping : Contains (Callee ctx) (Flipping ctx) :=
  fun _ {_ _ _ _ _ _} path => .viaFlipping path

theorem Callee.hasChecking : Contains (Callee ctx) (Checking ctx) :=
  fun _ {_ _ _ _ _ _} path => .viaChecking path

variable {parent : BorrowScope} {p : Validation.Context} {v : Input} {w : Buffers}
    {cfg out : Address} {rom : Rom} {time : Nat}

structure Links (parent : BorrowScope) (p : Validation.Context) (v : Input) (w : Buffers) where
  rows : PointRights parent p v w
  pair : PairCode (records p parent)

theorem finishBatch {tr : Decision.Trace} {a : Batch}
    (links : Links parent p v w) (valid : w.Valid v)
    (g : Rights (records p parent) s) (exit : Success.Start (records p parent) t)
    (h : Decision.Run (records p parent) rom v w.scratch cfg out a s tr t) :
    Flow (records p parent) (Callee (records p parent)) s
      (tr.observations ++ nativeEvents (Success.log t)) (Success.cpu t) := by
  have done := decision Callee.hasMultiplying Callee.hasCombining Callee.hasPreparing
    Callee.hasPointWork Callee.hasFlipping Callee.hasChecking
    links.pair valid.ready g exit h
  exact done.append (.wrapper done.next exit.run)

#print axioms finishBatch
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
