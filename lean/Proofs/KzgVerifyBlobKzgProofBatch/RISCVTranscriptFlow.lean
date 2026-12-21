import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEncodeWalk
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecodeFlow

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

variable {child : Extension ctx} {l : BlobRow} {time : Nat} {body : Events}
open EthLib.Cryptography.Kzg (Bytes48)
open Crypto.Baseline (Region)
open Crypto.Kzg.FrToBytes.RISCV64 (Image Invocation)

inductive Encoding (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | field {i m x es n y t} (c : Invocation (Serializer.target ctx.base))
      (serial : EncodeArgs.Serial ctx.parent c es t)
      (run : StagesRun env i m x (nativeEvents es) n y) : Encoding ctx env i m x (nativeEvents es) n y

theorem encoding {y : Bool} (accept : Contains child (Encoding ctx)) (g : Rights ctx s)
    (leg : Records.Leg ctx l y s time ops body t) :
    Flow ctx child s (nativeEvents ops ++ nativeEvents body) t := by
  obtain ⟨_,c,v,_,run⟩ := leg
  have setup := Flow.wrapper (child := child) g run.entry
  exact setup.append (.walk setup.next
    ⟨run.callRun.result.fixed 3 (by decide),run.callRun.result.fixed 4 (by decide)⟩ run.callRun.walk
    (fun env {_ _ _ _ _} r => accept env (.field (c.start.invoke v c.ready) run.callRun r)))

theorem transfer {r : PointRow} (g : Rights ctx s) (h : Records.Transfer ctx r s ops t) :
    Flow ctx child s (nativeEvents ops) t := by
  exact .wrapper g h.replay

theorem record {cs ps : Region} {c b : Bytes48} {tr : Records.RowLog}
    (accept : Contains child (Encoding ctx)) (g : Rights ctx s)
    (h : Records.Body ctx l cs ps c b s time tr t) :
    Flow ctx child s (nativeEvents tr.observations) t := by
  obtain ⟨_,_,_,key,point,value,_,proof⟩ := h.path
  have first := transfer (child := child) g key
  have one := encoding accept first.next point
  have two := encoding accept one.next value
  have last := transfer (child := child) two.next proof
  simpa only [Records.RowLog.observations,nativeEvents,List.map_append,List.append_assoc] using
    ((first.append one).append two).append last

theorem transcript {w : Buffers} {v : Input} {i : Nat} {tr : Records.Trace}
    (accept : Contains child (Encoding ctx)) (g : Rights ctx s)
    (h : Records.Run ctx w v i time s tr t) :
    Flow ctx child s (nativeEvents tr.observations) t := by
  induction h with
  | stop _ guard => exact .wrapper g guard.run
  | more turn _ ih =>
    have front := Flow.wrapper (child := child) g turn.guard.run
    have visit := record accept front.next turn.body
    have close := Flow.wrapper (child := child) visit.next turn.exit.run.1
    simpa only [Records.Trace.observations,nativeEvents,List.map_append] using
      ((front.append visit).append close).append (ih close.next)

#print axioms encoding
#print axioms transfer
#print axioms record
#print axioms transcript
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
