import Proofs.KzgVerifyCellKzgProofBatch.ARMJourney
import Proofs.KzgVerifyCellKzgProofBatch.ARMCheckFlow

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
open Crypto.ARM64.Imported (InstructionObservation)
open Arm64 (State)
open Entrance.Blocks (Path)
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)

variable {ctx : Context} {child : Extension ctx} {s t u w : State} {v : Input} {l : Layout}
    {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}


open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)
open Crypto.Kzg.VerifyImpl.ARM64.Stages (Fixed)
open Entrance
local notation "Machine" => Crypto.ARM64.CallFrame.State
variable {e f d : Log} {i : Nat}

open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open Crypto.Kzg.CellChallenge.ARM64 (Image)
open Entrance.Challenge (Invocation Delivery)
variable {img : Image} {rom : Rom} {a : Values}
  {es : Array CellChallenge.Entry} {h : Invocation ctx.place l v u p ys ps es s}
  {j : Delivery img h ctx.parent} {xs log weight front body zero totals setup callLog domain shifts reset rowsLog
    args resultLog weights layout final : Log}

inductive Callee (ctx : Context) (img : Image) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | decoder {i x e y} (run : Decoder ctx env i x e y) : Callee ctx img env i x e y
  | hash {i x e y} (run : Computing ctx img env i x e y) : Callee ctx img env i x e y
  | mul {i x e y} (run : Multiplying ctx env i x e y) : Callee ctx img env i x e y
  | g1 {i x e y} (run : Combining ctx env i x e y) : Callee ctx img env i x e y
  | add {i x e y} (run : Adding ctx env i x e y) : Callee ctx img env i x e y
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

theorem calculated (g : Rights ctx s) (r : Delivery.Calculated j rom a e t) :
    Flow ctx (Callee ctx img) s e t := by
  cases r with
  | mk run =>
    exact terms Callee.hashIn Callee.mulIn Callee.g1In Callee.addIn Callee.expIn
      Callee.interpIn Callee.powerIn g run

theorem verdict {m : Machine} (g : Rights ctx s) (r : Delivery.Verdict j rom a e m) :
    Flow ctx (Callee ctx img) s e m.cpu := by
  cases r with
  | mk before after =>
    have first := calculated g before
    exact first.append (check Callee.pointIn Callee.flipIn Callee.pairIn first.next after)

theorem computed (g : Rights ctx s)
    (r : Validation.Computed img rom ctx.parent ctx.place l v u p ys ps s e t) :
    Flow ctx (Callee ctx img) s e t := by
  cases r with
  | mk _ _ run =>
    cases run with
    | mk work last =>
      have first := verdict g work
      exact first.append (.wrapper first.next last)

theorem journey (g : Rights ctx s) (pc : s.pc = ctx.place.base)
    (r : Validation.Journey img rom ctx.parent ctx.place l v s e t) :
    Flow ctx (Callee ctx img) s e t := by
  cases r with
  | early _ run => exact validation Callee.decoderIn g pc run
  | reject _ run _ last =>
    have first := validation (Callee.decoderIn (img := img)) g pc run
    exact first.append (.wrapper first.next last)
  | success _ run done =>
    have first := validation (Callee.decoderIn (img := img)) g pc run
    exact first.append (computed first.next done)

#print axioms calculated
#print axioms verdict
#print axioms computed
#print axioms journey
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
