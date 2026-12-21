import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleTerms
import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleFlow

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

theorem scaled
    (hash : Contains child (Computing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (held : LinearHeld ctx) (add : Contains child (Adding ctx))
    (vec : Contains child (VectorSchedule ctx)) (clr : Contains child (Clearing ctx))
    (exp : Contains child (Expanding ctx))
    (interp : Contains child (Interpolating ctx))
    (pow : Contains child (Exponentiating ctx)) (g : Rights ctx s)
    (r : Delivery.Scaled j rom a xs log weight front body zero totals setup callLog domain shifts reset rowsLog args resultLog weights t) :
    Flow ctx child s (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rowsLog ++ args ++ resultLog ++ weights) t := by
  have first := evaluated hash mul g1 held add vec clr exp interp g r.previous
  exact first.append (scale pow mul first.next r.run)

theorem terms
    (hash : Contains child (Computing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (held : LinearHeld ctx) (add : Contains child (Adding ctx))
    (vec : Contains child (VectorSchedule ctx)) (clr : Contains child (Clearing ctx))
    (exp : Contains child (Expanding ctx))
    (interp : Contains child (Interpolating ctx))
    (pow : Contains child (Exponentiating ctx)) (g : Rights ctx s)
    (r : Delivery.Terms j rom a xs log weight front body zero totals setup callLog domain shifts reset rowsLog args resultLog weights layout final t) :
    Flow ctx child s (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rowsLog ++ args ++ resultLog ++ weights ++ layout ++ final) t := by
  have first := scaled hash mul g1 held add vec clr exp interp pow g r.previous
  rw [List.append_assoc (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rowsLog ++ args ++ resultLog ++ weights)]
  exact first.append (combination g1 held first.next r.result.site r.result.path r.result.body)

#print axioms scaled
#print axioms terms
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
