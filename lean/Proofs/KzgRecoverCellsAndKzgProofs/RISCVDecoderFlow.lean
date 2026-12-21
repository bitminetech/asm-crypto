import Proofs.KzgVerifyBlobKzgProof.RISCVWalk
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVDecoder

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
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
open Crypto.Kzg.VerifyCellKzgProofBatch (RowTrace ValidationLoop)
open Entrance
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {ys : List CosetEvals} {ps : List KZGProof}

open Entrance.Blocks (Path)
abbrev Row := RowTrace (List Access) (List Access)
def visits (r : Row) := r.test ++ r.args ++ r.body ++ r.tail

theorem traversal {α : Type} {loop : ValidationLoop CPU (List Access) (List Access) α}
    {n log result}
    (step : ∀ {ys s r y t}, loop.step ys s r y t → Rights ctx s → Flow ctx child s (nativeEvents (visits r)) t)
    (exitPath : ∀ {s xs t}, loop.exitPath s xs t → Path ctx.place s xs t)
    (g : Rights ctx s) (h : loop.Run n s log result t) :
    Flow ctx child s (nativeEvents (Rows.flatten log)) t := by
  have reach {rs ys u} (p : loop.Reach s rs ys u) :
      Flow ctx child s (nativeEvents (rs.flatMap visits)) u := by
    induction p with
    | start => exact .nil g
    | append _ r _ ih =>
      rw [List.flatMap_append,List.flatMap_singleton]
      simpa only [nativeEvents,List.map_append] using ih.append (step r ih.next)
  cases h with
  | complete prev _ tail =>
    have before := reach prev
    simpa only [Rows.flatten,visits,nativeEvents,List.map_append] using before.append (.wrapper before.next (exitPath tail))
  | error prev r =>
    have before := reach prev
    change Flow ctx child s (nativeEvents ((_ ++ [_]).flatMap visits ++ [])) _
    rw [List.append_nil,List.flatMap_append,List.flatMap_singleton]
    simpa only [nativeEvents,List.map_append] using before.append (step r before.next)

theorem cells {log result} (accept : Contains child (Decoder ctx))
    (g : Rights ctx s) (h : Rows.Run ctx.place l v u s log result t) :
    Flow ctx child s (nativeEvents (Rows.flatten log)) t := by
  refine traversal (loop := Rows.traversal ctx.place l v u) ?_ (fun {_ _ _} last => last.1) g h
  intro ys s r y t step perm
  change Rows.Step ctx.place l v u ys s r y t at step
  cases step with
  | more visit tail _ | bad visit tail _ _ _ =>
    have before := cell accept perm visit
    simpa only [visits,nativeEvents,List.map_append] using before.append (.wrapper before.next tail)


#print axioms traversal
#print axioms cells
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
