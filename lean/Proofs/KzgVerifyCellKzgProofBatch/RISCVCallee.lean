import Proofs.KzgVerifyCellKzgProofBatch.RISCVSuccessFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVValidationFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (BorrowScope Address Authority)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.BlsXmd.RISCV64 (Plain)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

open Crypto.Kzg.CellChallenge.RISCV64 (Image)
variable {img : Image}

inductive Callee (ctx : Context) (img : Image) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | hashing {i m x e n y} (run : Hashing ctx img env i m x e n y) :
      Callee ctx img env i m x e n y
  | multiplying {i m x e n y} (run : Multiplying ctx env i m x e n y) :
      Callee ctx img env i m x e n y
  | combining {i m x e n y} (run : Combining ctx env i m x e n y) :
      Callee ctx img env i m x e n y
  | decoder {i m x e n y} (run : Decoder ctx env i m x e n y) :
      Callee ctx img env i m x e n y
  | generating {i m x e n y} (run : Generating ctx env i m x e n y) :
      Callee ctx img env i m x e n y
  | interpolating {i m x e n y} (run : Interpolating ctx env i m x e n y) :
      Callee ctx img env i m x e n y
  | exponentiating {i m x e n y} (run : Exponentiating ctx env i m x e n y) :
      Callee ctx img env i m x e n y
  | pointWork {i m x e n y} (run : PointWork ctx env i m x e n y) :
      Callee ctx img env i m x e n y
  | checking {i m x e n y} (run : Checking ctx env i m x e n y) :
      Callee ctx img env i m x e n y

structure Links (ctx : Context) : Prop where
  points : PointAccess ctx
  win : RootWindows ctx
  reverse : ReversalCode ctx
  powers : PowerWindows ctx

theorem Links.arithmetic (h : Links ctx) : Arithmetic ctx (Callee ctx img) img :=
  ⟨fun _ {_ _ _ _ _ _} p => .hashing p,
    fun _ {_ _ _ _ _ _} p => .multiplying p,
    fun _ {_ _ _ _ _ _} p => .combining p,
    fun _ {_ _ _ _ _ _} p => .decoder p,
    fun _ {_ _ _ _ _ _} p => .generating p,
    h.win,h.reverse,
    fun _ {_ _ _ _ _ _} p => .interpolating p,
    fun _ {_ _ _ _ _ _} p => .exponentiating p,h.powers⟩

#print axioms Links.arithmetic
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
