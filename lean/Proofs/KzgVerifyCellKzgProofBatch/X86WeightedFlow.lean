import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationWeighted
import Proofs.KzgVerifyCellKzgProofBatch.X86SumFlow
import Proofs.KzgVerifyCellKzgProofBatch.X86LinearFlow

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

inductive Clearing (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | step {i x e y} (run : LinkedSchedule
      (Clear.family (Calls.bytes ctx.place.adx .verify) ctx.place.base)
      ctx.place.auth env i x e y) : Clearing ctx env i x e y

theorem clear (accept : Contains child (Clearing ctx)) (g : Rights ctx s)
    (h : Clear.Path ctx.place s e t) : Flow ctx child s e t :=
  .linked g h g.perm (fun _ j hj => g.perm.exec _ (ctx.place.text.code j hj).2)
    (fun env {_ _ _} run => accept env (.step run))

theorem accumulated
    (hash : Contains child (Computing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (held : LinearHeld ctx) (add : Contains child (Adding ctx))
    (vec : Contains child (VectorSchedule ctx)) (clr : Contains child (Clearing ctx)) (g : Rights ctx s)
    (r : Delivery.Accumulated j rom a xs log weight front body zero totals t) :
    Flow ctx child s (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals) t := by
  have first := firstTerm hash mul g1 held g r.journey
  have cleared := first.append (clear clr first.next r.clear.path)
  exact cleared.append (sums add vec cleared.next r.loop)

theorem weighted
    (hash : Contains child (Computing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (held : LinearHeld ctx) (add : Contains child (Adding ctx))
    (vec : Contains child (VectorSchedule ctx)) (clr : Contains child (Clearing ctx)) (g : Rights ctx s)
    (r : Delivery.Weighted j rom a xs log weight front body zero totals setup callLog t) :
    Flow ctx child s (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals ++ setup ++ callLog) t := by
  have first := accumulated hash mul g1 held add vec clr g r.previous
  rw [List.append_assoc (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals)]
  exact first.append (combination g1 held first.next r.result.site r.result.path r.result.body)

#print axioms clear
#print axioms accumulated
#print axioms weighted
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
