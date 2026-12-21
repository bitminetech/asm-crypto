import Proofs.KzgVerifyCellKzgProofBatch.X86ResetFlow
import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationEvaluated
import Proofs.KzgVerifyCellKzgProofBatch.X86RowFlow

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

theorem integrated
    (hash : Contains child (Computing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (held : LinearHeld ctx) (add : Contains child (Adding ctx))
    (vec : Contains child (VectorSchedule ctx)) (clr : Contains child (Clearing ctx))
    (exp : Contains child (Expanding ctx))
    (interp : Contains child (Interpolating ctx)) (g : Rights ctx s)
    (r : Delivery.Integrated j rom a xs log weight front body zero totals setup callLog domain shifts reset rowsLog t) :
    Flow ctx child s (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rowsLog) t := by
  have first := cleared hash mul g1 held add vec clr exp g r.cleared
  exact first.append (integrate mul add vec interp first.next r.run)

theorem evaluated
    (hash : Contains child (Computing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (held : LinearHeld ctx) (add : Contains child (Adding ctx))
    (vec : Contains child (VectorSchedule ctx)) (clr : Contains child (Clearing ctx))
    (exp : Contains child (Expanding ctx))
    (interp : Contains child (Interpolating ctx)) (g : Rights ctx s)
    (r : Delivery.Evaluated j rom a xs log weight front body zero totals setup callLog domain shifts reset rowsLog args resultLog t) :
    Flow ctx child s (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rowsLog ++ args ++ resultLog) t := by
  have first := integrated hash mul g1 held add vec clr exp interp g r.previous
  rw [List.append_assoc (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset ++ rowsLog)]
  exact first.append (combination g1 held first.next r.result.site r.result.path r.result.body)

#print axioms integrated
#print axioms evaluated
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
