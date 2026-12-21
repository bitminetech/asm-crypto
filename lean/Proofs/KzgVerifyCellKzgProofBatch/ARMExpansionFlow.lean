import Proofs.KzgG1Fft.ARMPlatform
import Proofs.KzgRootsOfUnity.Qualified.ARMPlatform
import Proofs.KzgVerifyCellKzgProofBatch.ARMExpansionWeighted
import Proofs.KzgVerifyCellKzgProofBatch.ARMSumFlow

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

open Crypto.Kzg.RootsOfUnity.Qualified.ARM64 (imageAt path_preserves_platform)

inductive Expanding (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | roots {i x e y} (run : FramedSchedule (imageAt (Expansion.target ctx.place .roots))
      env modelStep (modelEnvironment env) i x e y) : Expanding ctx env i x e y
  | reverse {i x e y} (run : FramedSchedule
      (fun _ : Unit => Crypto.KzgBitReversal.ARM64.image (Expansion.target ctx.place .reverse))
      env modelStep (modelEnvironment env) i x e y) : Expanding ctx env i x e y

theorem reversalFixed {base : BitVec 64}
    (path : LinkedExecution (fun _ : Unit => Crypto.KzgBitReversal.ARM64.image base) s e t) :
    Fixed true s t := by
  induction path with
  | nil => exact .of_full (Crypto.AES128CTR.ARM64.RegisterFrame.refl _ _)
  | @step state _ op _ _ _ _ site _ _ ih =>
    exact Fixed.trans (.frame (G1Fft.ARM64.reverse_checked state base op site) (by decide)) ih

theorem expansion (accept : Contains child (Expanding ctx)) (g : Rights ctx s)
    (r : Expansion.Run ctx.place s e t) : Flow ctx child s e t := by
  cases r with
  | @done _ _ _ _ mid out first second roots reverse =>
    have one := Flow.wrapper (child := child) g roots.path
    have two := one.append (.linked one.next (.frame (path_preserves_platform roots.body.path) (by decide))
      roots.body.path (fun env {_ _ _} way => .call (accept env (.roots way))))
    have three := two.append (.wrapper two.next reverse.path)
    have path := reverse.body.path
    unfold Expansion.ReversePath at path
    rw [second.machine] at path
    exact three.append (.linked three.next (reversalFixed path) path
      (fun env {_ _ _} way => .call (accept env (.reverse way))))

theorem expanded
    (hash : Contains child (Computing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (add : Contains child (Adding ctx))
    (exp : Contains child (Expanding ctx)) (g : Rights ctx s)
    (r : Delivery.Expanded j rom a xs log weight front body zero totals setup callLog domain t) :
    Flow ctx child s (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain) t := by
  have first := weighted hash mul g1 add g r.weighted
  exact first.append (expansion exp first.next r.run)

#print axioms reversalFixed
#print axioms expansion
#print axioms expanded
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
