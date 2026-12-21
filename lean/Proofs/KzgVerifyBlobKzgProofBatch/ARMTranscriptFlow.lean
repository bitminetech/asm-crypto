import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeWalk
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecodeFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)

local notation "Machine" => Crypto.ARM64.CallFrame.State


variable {ctx : Context} {s t u : State} {e f : Log} {ops : Events}

variable {child : Extension ctx} {l : BlobRow} {time : Nat} {body : Events}
open EthLib.Cryptography.Kzg (Bytes48)
open Crypto.Baseline (Region)
open Crypto.Kzg.FrToBytes.ARM64 (imageAt)

inductive Encoding (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | field {i x e y}
      (run : FramedSchedule (imageAt (Serializer.target ctx.base)) env modelStep
        (modelEnvironment env) i x e y) : Encoding ctx env i x e y

theorem encoding {y : Bool} (accept : Contains child (Encoding ctx)) (g : Rights ctx s)
    (leg : Records.Leg ctx l y s time ops body t) :
    Flow ctx child s (ops ++ body) t := by
  obtain ⟨_,c,v,run⟩ := leg
  have setup := Flow.wrapper (child := child) g run.entry
  have path := EncodeArgs.resume run.callRun
  exact setup.append (.linked setup.next (.abi run.callRun.result.abi) path (fun env {_ _ _} r => accept env (.field r)))

theorem transfer {r : PointRow} (g : Rights ctx s) (h : Records.Transfer ctx r s ops t) :
    Flow ctx child s ops t := by
  exact .wrapper g h.replay

theorem record {cs ps : Region} {c b : Bytes48} {tr : Records.RowLog}
    (accept : Contains child (Encoding ctx)) (g : Rights ctx s)
    (h : Records.Body ctx l cs ps c b s time tr t) :
    Flow ctx child s tr.observations t := by
  obtain ⟨_,_,_,key,point,value,_,proof⟩ := h.path
  have first := transfer (child := child) g key
  have one := encoding accept first.next point
  have two := encoding accept one.next value
  have last := transfer (child := child) two.next proof
  simpa only [Records.RowLog.observations,List.append_assoc] using
    ((first.append one).append two).append last

theorem transcript {w : Buffers} {v : Input} {i : Nat} {tr : Records.Trace}
    (accept : Contains child (Encoding ctx)) (g : Rights ctx s)
    (h : Records.Run ctx w v i time s tr t) :
    Flow ctx child s tr.observations t := by
  induction h with
  | stop _ guard => exact .wrapper g guard.run
  | more turn _ ih =>
    have front := Flow.wrapper (child := child) g turn.guard.run
    have visit := record accept front.next turn.body
    have close := Flow.wrapper (child := child) visit.next turn.exit.run.1
    exact ((front.append visit).append close).append (ih close.next)

#print axioms encoding
#print axioms transfer
#print axioms record
#print axioms transcript
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
