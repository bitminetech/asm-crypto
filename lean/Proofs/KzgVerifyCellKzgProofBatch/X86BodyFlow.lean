import Proofs.KzgVerifyCellKzgProofBatch.X86Journey
import Proofs.KzgVerifyCellKzgProofBatch.X86CheckFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
open Crypto.Baseline (BorrowScope Address Authority KeepsBorrowed)
open X86
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open Crypto.Kzg.VerifyImpl.X86_64.Stages (Held)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native (platform)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)

variable {ctx : Context} {child : Extension ctx} {s t u w : Cpu} {v : Input} {l : Layout}
    {e f d : Log} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}


open Entrance

open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open Crypto.Kzg.CellChallenge.X86_64 (Image)
open Entrance.Challenge (Invocation Delivery)
variable {img : Crypto.Kzg.CellChallenge.X86_64.Image} {rom : Rom} {a : Values}
  {es : Array CellChallenge.Entry} {h : Invocation ctx.place l v u p ys ps es s}
  {j : Delivery img h ctx.parent} {xs log weight front body zero totals setup callLog domain shifts reset rowsLog
    args resultLog weights layout final : Log}
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]

inductive Callee (ctx : Context) (img : Crypto.Kzg.CellChallenge.X86_64.Image) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | decoder {i x e y} (run : Decoder ctx env i x e y) : Callee ctx img env i x e y
  | hash {i x e y} (run : Computing ctx img env i x e y) : Callee ctx img env i x e y
  | mul {i x e y} (run : Multiplying ctx env i x e y) : Callee ctx img env i x e y
  | g1 {i x e y} (run : Combining ctx env i x e y) : Callee ctx img env i x e y
  | add {i x e y} (run : Adding ctx env i x e y) : Callee ctx img env i x e y
  | vec {i x e y} (run : VectorSchedule ctx env i x e y) : Callee ctx img env i x e y
  | clr {i x e y} (run : Clearing ctx env i x e y) : Callee ctx img env i x e y
  | exp {i x e y} (run : Expanding ctx env i x e y) : Callee ctx img env i x e y
  | interp {i x e y} (run : Interpolating ctx env i x e y) : Callee ctx img env i x e y
  | power {i x e y} (run : Exponentiating ctx env i x e y) : Callee ctx img env i x e y
  | point {i x e y} (run : Points ctx env i x e y) : Callee ctx img env i x e y
  | flip {i x e y} (run : Twisting ctx env i x e y) : Callee ctx img env i x e y
  | pair {i x e y} (run : Checking ctx env i x e y) : Callee ctx img env i x e y

theorem Callee.decoderIn : Contains (Callee ctx img) (Decoder ctx) :=
  fun _ {_ _ _ _} way => .decoder way
theorem Callee.hashIn : Contains (Callee ctx img) (Computing ctx img) :=
  fun _ {_ _ _ _} way => .hash way
theorem Callee.mulIn : Contains (Callee ctx img) (Multiplying ctx) :=
  fun _ {_ _ _ _} way => .mul way
theorem Callee.g1In : Contains (Callee ctx img) (Combining ctx) :=
  fun _ {_ _ _ _} way => .g1 way
theorem Callee.addIn : Contains (Callee ctx img) (Adding ctx) :=
  fun _ {_ _ _ _} way => .add way
theorem Callee.vecIn : Contains (Callee ctx img) (VectorSchedule ctx) :=
  fun _ {_ _ _ _} way => .vec way
theorem Callee.clrIn : Contains (Callee ctx img) (Clearing ctx) :=
  fun _ {_ _ _ _} way => .clr way
theorem Callee.expIn : Contains (Callee ctx img) (Expanding ctx) :=
  fun _ {_ _ _ _} way => .exp way
theorem Callee.interpIn : Contains (Callee ctx img) (Interpolating ctx) :=
  fun _ {_ _ _ _} way => .interp way
theorem Callee.powerIn : Contains (Callee ctx img) (Exponentiating ctx) :=
  fun _ {_ _ _ _} way => .power way
theorem Callee.pointIn : Contains (Callee ctx img) (Points ctx) :=
  fun _ {_ _ _ _} way => .point way
theorem Callee.flipIn : Contains (Callee ctx img) (Twisting ctx) :=
  fun _ {_ _ _ _} way => .flip way
theorem Callee.pairIn : Contains (Callee ctx img) (Checking ctx) :=
  fun _ {_ _ _ _} way => .pair way

structure Images (ctx : Context) : Prop where
  decode : Text ctx
  linear : LinearHeld ctx
  point : PointCode ctx
  pair : PairCode ctx

theorem calculated (images : Images ctx) (g : Rights ctx s) (r : Delivery.Calculated j rom a e t) :
    Flow ctx (Callee ctx img) s e t := by
  cases r with
  | mk run =>
    exact terms Callee.hashIn Callee.mulIn Callee.g1In images.linear Callee.addIn
      Callee.vecIn Callee.clrIn Callee.expIn
      Callee.interpIn Callee.powerIn g run

theorem verdict {m : Cpu} (images : Images ctx) (g : Rights ctx s) (r : Delivery.Verdict j rom a e m) :
    Flow ctx (Callee ctx img) s e m := by
  cases r with
  | mk before after =>
    have first := calculated images g before
    exact first.append (check Callee.pointIn Callee.flipIn Callee.vecIn Callee.pairIn
      images.point images.pair first.next after)

theorem computed (images : Images ctx) (g : Rights ctx s)
    (r : Validation.Computed img rom ctx.parent ctx.place l v u p ys ps s e t) :
    Flow ctx (Callee ctx img) s e t := by
  cases r with
  | mk _ _ run =>
    cases run with
    | mk work last =>
      have first := verdict images g work
      exact first.append (.gateRun first.next last)

theorem journey (images : Images ctx) (g : Rights ctx s) (pc : s.rip = ctx.place.base)
    (r : Validation.Journey img rom ctx.parent ctx.place l v s e t) :
    Flow ctx (Callee ctx img) s e t := by
  cases r with
  | early _ run => exact validation Callee.decoderIn images.decode g pc run
  | reject _ run _ last =>
    have first := validation (Callee.decoderIn (img := img)) images.decode g pc run
    exact first.append (.gateRun first.next last)
  | success _ run done =>
    have first := validation (Callee.decoderIn (img := img)) images.decode g pc run
    exact first.append (computed images first.next done)


#print axioms calculated
#print axioms verdict
#print axioms computed
#print axioms journey
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
