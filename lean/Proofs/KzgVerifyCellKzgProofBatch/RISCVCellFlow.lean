import Proofs.KzgVerifyBlobKzgProof.RISCVWalk
import Proofs.KzgVerifyCellKzgProofBatch.RISCVDecoder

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

open Entrance.Blocks (Path)
theorem cell {args : Events} (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (h : Cells.Visit ctx.place l v u p ys s ops args body t) :
    Flow ctx child s (nativeEvents ops ++ nativeEvents args ++ nativeEvents body) t := by
  have guard := Flow.wrapper (child := child) g h.guardPath
  have front := guard.append (.wrapper guard.next h.prefixRun)
  have walk := Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages.parse_walk h.result.path
    (fun j => ⟨h.invoke.site.images j,h.invoke.site.executable j⟩)
  exact front.append (.walk front.next ⟨h.result.fixed 3 (by decide),h.result.fixed 4 (by decide)⟩
    walk (fun env {_ _ _ _ _} run => accept env (.native run)))

abbrev Row := RowTrace (List Access) (List Access)
def visits (r : Row) := nativeEvents r.test ++ nativeEvents r.args ++ nativeEvents r.body ++ nativeEvents r.tail

theorem traversal {α : Type} {loop : ValidationLoop CPU (List Access) (List Access) α}
    {n log result}
    (step : ∀ {ys s r y t}, loop.step ys s r y t → Rights ctx s → Flow ctx child s (visits r) t)
    (exitPath : ∀ {s xs t}, loop.exitPath s xs t → Path ctx.place s xs t)
    (g : Rights ctx s) (h : loop.Run n s log result t) :
    Flow ctx child s (rows nativeEvents log) t := by
  have reach {rs ys u} (p : loop.Reach s rs ys u) :
      Flow ctx child s (rs.flatMap visits) u := by
    induction p with
    | start => exact .nil g
    | append _ r _ ih =>
      rw [List.flatMap_append,List.flatMap_singleton]
      exact ih.append (step r ih.next)
  cases h with
  | complete prev _ tail =>
    have before := reach prev
    exact before.append (.wrapper before.next (exitPath tail))
  | error prev r =>
    have before := reach prev
    change Flow ctx child s ((_ ++ [_]).flatMap visits ++ []) _
    rw [List.append_nil,List.flatMap_append,List.flatMap_singleton]
    exact before.append (step r before.next)

theorem cells {log result} (accept : Contains child (Decoder ctx))
    (g : Rights ctx s) (h : Cells.Run ctx.place l v u p s log result t) :
    Flow ctx child s (rows nativeEvents log) t := by
  refine traversal (loop := Cells.traversal ctx.place l v u p) ?_ (fun {_ _ _} last => last.1) g h
  intro ys s r y t step perm
  change Cells.Step ctx.place l v u p ys s r y t at step
  cases step with
  | more visit _ tail _ | bad visit _ tail _ =>
    have before := cell accept perm visit
    exact before.append (.wrapper before.next tail)


#print axioms cell
#print axioms traversal
#print axioms cells
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
