import Proofs.KzgVerifyCellKzgProofBatch.RISCVInnerFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVExponentFlow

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
open EthLib.Cryptography.Bls (Fr)
variable {a : Values} {poly : Array CosetEvals} {i : Nat}
theorem scaleTurn (pow : Contains child (Exponentiating ctx)) (win : PowerWindows ctx) (mul : Contains child (Multiplying ctx))
    (g : Rights ctx s) (r : Scale.Turn ctx.place l v p a poly u i s ops) :
    Flow ctx child s (nativeEvents ops) (Scale.next ctx.place s) := by
  obtain ⟨req,_,_,_,_,_,rfl,head,power,mid,product,tail⟩ := r.ran
  have first := Flow.wrapper (child := child) g head
  have second := first.append (exponentiate pow win first.next req.child req.cpu power.path)
  have args := second.append (.wrapper second.next mid)
  have work := args.append (multiplyAt mul args.next r.site.machine product)
  simpa only [nativeEvents,List.map_append] using work.append (.wrapper work.next tail)

theorem scaleHistory (pow : Contains child (Exponentiating ctx)) (win : PowerWindows ctx) (mul : Contains child (Multiplying ctx))
    (g : Rights ctx s) (r : Scale.History ctx.place l v p a poly u s i t ops) :
    Flow ctx child s (nativeEvents ops) t := by
  induction r with
  | start => exact .nil g
  | step _ step ih => simpa only [nativeEvents,List.map_append] using ih.append (scaleTurn pow win mul ih.next step)

theorem scale (pow : Contains child (Exponentiating ctx)) (win : PowerWindows ctx) (mul : Contains child (Multiplying ctx))
    (g : Rights ctx s) (r : Scale.Execution ctx.place l v p a poly u s ops t) :
    Flow ctx child s (nativeEvents ops) t := by
  obtain ⟨_,_,rfl,head,_,loop⟩ := r.ran
  have first := Flow.wrapper (child := child) g head
  cases loop with
  | finish reach last _ =>
    have work := scaleHistory pow win mul first.next reach
    simpa only [nativeEvents,List.map_append] using first.append (work.append (.wrapper work.next last))


#print axioms scaleTurn
#print axioms scaleHistory
#print axioms scale
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
