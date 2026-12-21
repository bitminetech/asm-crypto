import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleTerms
import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleFlow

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

theorem scaled
    (hash : Contains child (Computing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (add : Contains child (Adding ctx))
    (exp : Contains child (Expanding ctx))
    (interp : Contains child (Interpolating ctx))
    (pow : Contains child (Exponentiating ctx)) (g : Rights ctx s)
    (r : Delivery.Scaled j rom a xs log weight front body zero totals setup callLog domain shifts reset rowsLog args resultLog weights t) :
    Flow ctx child s (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rowsLog ++ args ++ resultLog ++ weights) t := by
  have first := evaluated hash mul g1 add exp interp g r.previous
  exact first.append (scale pow mul first.next r.run)

theorem terms
    (hash : Contains child (Computing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (add : Contains child (Adding ctx))
    (exp : Contains child (Expanding ctx))
    (interp : Contains child (Interpolating ctx))
    (pow : Contains child (Exponentiating ctx)) (g : Rights ctx s)
    (r : Delivery.Terms j rom a xs log weight front body zero totals setup callLog domain shifts reset rowsLog args resultLog weights layout final t) :
    Flow ctx child s (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rowsLog ++ args ++ resultLog ++ weights ++ layout ++ final) t := by
  have first := scaled hash mul g1 add exp interp pow g r.previous
  rw [List.append_assoc (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rowsLog ++ args ++ resultLog ++ weights)]
  exact first.append (combination g1 first.next r.result.site r.result.path r.result.body)

#print axioms scaled
#print axioms terms
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
