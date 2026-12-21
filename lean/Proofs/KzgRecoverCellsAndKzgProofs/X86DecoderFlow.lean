import Proofs.KzgRecoverCellsAndKzgProofs.X86Decoder

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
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
open Crypto.Kzg.VerifyCellKzgProofBatch (RowTrace ValidationLoop)
open Entrance

variable {ctx : Context} {child : Extension ctx} {s t u w : Cpu} {v : Input} {l : Layout}
    {e f d : Log} {ys : List CosetEvals} {ps : List KZGProof}

abbrev Row := RowTrace Event Event
def visits (r : Row) := r.test ++ r.args ++ r.body ++ r.tail

theorem traversal {α : Type} {loop : ValidationLoop Cpu Event Event α}
    {n log result}
    (step : ∀ {ys s r y t}, loop.step ys s r y t → Rights ctx s → Flow ctx child s (visits r) t)
    (exitPath : ∀ {s xs t}, loop.exitPath s xs t → Entrance.Blocks.Path ctx.place s xs t)
    (g : Rights ctx s) (h : loop.Run n s log result t) :
    Flow ctx child s (Rows.flatten log) t := by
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
    (g : Rights ctx s) (h : Rows.Run ctx.place l v u s log result t) :
    Flow ctx child s (Rows.flatten log) t := by
  refine traversal (loop := Rows.traversal ctx.place l v u) ?_ (fun {_ _ _} last => last.1) g h
  intro ys s r y t step perm
  change Rows.Step ctx.place l v u ys s r y t at step
  cases step with
  | more visit tail _ _ _ | bad visit tail _ _ _ =>
    have before := cell accept perm visit
    exact before.append (.wrapper before.next tail)

#print axioms traversal
#print axioms cells
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
