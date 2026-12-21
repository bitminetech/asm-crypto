import Proofs.KzgVerifyCellKzgProofBatch.RISCVLinearFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVInnerFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVExpansionFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVResetPair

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

open Entrance
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open Crypto.Kzg.CellChallenge.RISCV64 (Image)
open Entrance.Challenge (Invocation Delivery)
variable {img : Image} {rom : Rom} {a : Values}
  {es : Array CellChallenge.Entry} {h : Invocation ctx.place l v u p ys ps es s}
  {j : Delivery img h ctx.parent} {xs log weight front zero totals setup callLog domain shifts reset rowsLog
    args resultLog weights layout final : Events}

theorem accumulated
    (hash : Contains child (Hashing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (add : Contains child (Decoder ctx)) (g : Rights ctx s) (text : j.Text)
    (r : Delivery.Accumulated j rom a xs log weight front body zero totals t) :
    Flow ctx child s (nativeEvents (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals)) t := by
  have first := firstTerm hash mul g1 g text r.journey
  have cleared := first.append (.wrapper first.next r.clear.path)
  simpa only [nativeEvents,List.map_append,List.append_assoc] using cleared.append (sums add cleared.next r.loop)

theorem weighted
    (hash : Contains child (Hashing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (add : Contains child (Decoder ctx)) (g : Rights ctx s) (text : j.Text)
    (r : Delivery.Weighted j rom a xs log weight front body zero totals setup callLog t) :
    Flow ctx child s (nativeEvents (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals ++ setup ++ callLog)) t := by
  have first := accumulated hash mul g1 add g text r.previous
  simpa only [nativeEvents,List.map_append,List.append_assoc] using first.append (combination g1 first.next r.result.site r.result.path r.result.body)

theorem expanded
    (hash : Contains child (Hashing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (add : Contains child (Decoder ctx))
    (exp : Contains child (Generating ctx)) (win : RootWindows ctx) (rev : ReversalCode ctx) (g : Rights ctx s) (text : j.Text)
    (r : Delivery.Expanded j rom a xs log weight front body zero totals setup callLog domain t) :
    Flow ctx child s (nativeEvents (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain)) t := by
  have first := weighted hash mul g1 add g text r.weighted
  simpa only [nativeEvents,List.map_append,List.append_assoc] using first.append (expansion exp add win rev first.next r.run)

theorem cleared
    (hash : Contains child (Hashing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (add : Contains child (Decoder ctx))
    (exp : Contains child (Generating ctx)) (win : RootWindows ctx) (rev : ReversalCode ctx) (g : Rights ctx s) (text : j.Text)
    (r : Delivery.Cleared j rom a xs log weight front body zero totals setup callLog domain shifts reset t) :
    Flow ctx child s (nativeEvents (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain ++ shifts ++ reset)) t := by
  have first := expanded hash mul g1 add exp win rev g text r.shifted.expanded
  have second := first.append (.wrapper first.next r.shifted.run.path)
  simpa only [nativeEvents,List.map_append,List.append_assoc] using second.append (.wrapper second.next r.run.path)


#print axioms accumulated
#print axioms weighted
#print axioms expanded
#print axioms cleared
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
