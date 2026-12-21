import Proofs.KzgVerifyBlobKzgProofBatch.X86EncodeWalk
import Proofs.KzgVerifyBlobKzgProofBatch.X86DecodeFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open X86
open Crypto.Baseline (KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)



variable {ctx : Context} {s t u : Cpu} {e f : Log} {ops : Events}

variable {child : Extension ctx} {l : BlobRow} {time : Nat} {body : Events}
open EthLib.Cryptography.Kzg (Bytes48)
open Crypto.Baseline (Region)
open Crypto.Kzg.FrToBytes.X86_64 (family Invocation)

inductive Encoding (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | field {i x e y} (c : Invocation (Serializer.target ctx.base))
      (run : LinkedSchedule (family (Serializer.target ctx.base)) c.serialAuthority env i x e y) :
      Encoding ctx env i x e y

theorem encoding {y : Bool} (accept : Contains child (Encoding ctx)) (g : Rights ctx s)
    (leg : Records.Leg ctx l y s time ops body t) :
    Flow ctx child s (ops ++ body) t := by
  obtain ⟨_,c,v,run⟩ := leg
  have setup := Flow.wrapper (child := child) g run.entry
  let inv := c.start.invoke v c.ready
  have path := EncodeArgs.serial run.callRun.path
  obtain ⟨small,held⟩ := EncodeArgs.permissions (c := inv) c.ready.protect c.ready.use
  exact setup.append (.linked setup.next path small held (fun env {_ _ _} r => accept env (.field inv r)))

theorem transfer {r : PointRow} (g : Rights ctx s) (h : Records.Transfer ctx r s ops t) :
    Flow ctx child s ops t := by
  obtain ⟨_,_,_,rfl,first,last⟩ := h.replay
  have front := Flow.wrapper (child := child) g first
  exact front.append (.wrapper front.next (basic (ctx := ctx) last))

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
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
