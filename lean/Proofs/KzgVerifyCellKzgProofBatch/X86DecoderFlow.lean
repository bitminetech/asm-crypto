import Proofs.KzgVerifyCellKzgProofBatch.X86Decoder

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

abbrev Row := RowTrace Event Event
def visits (r : Row) := r.test ++ r.args ++ r.body ++ r.tail
def keyEvents (r : Commitments.Round) := r.test ++ r.args ++ r.body ++ r.tail

theorem traversal {α : Type} {loop : ValidationLoop Cpu Event Event α}
    {n log result}
    (step : ∀ {ys s r y t}, loop.step ys s r y t → Rights ctx s → Flow ctx child s (visits r) t)
    (exitPath : ∀ {s xs t}, loop.exitPath s xs t → Entrance.Rows.Path ctx.place s xs t)
    (g : Rights ctx s) (h : loop.Run n s log result t) :
    Flow ctx child s (rows id log) t := by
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
    Flow ctx child s (rows id log) t := by
  refine traversal (loop := Cells.traversal ctx.place l v u p) ?_ (fun {_ _ _} last => last.1) g h
  intro ys s r y t step perm
  change Cells.Step ctx.place l v u p ys s r y t at step
  cases step with
  | more visit _ tail _ | bad visit _ tail _ =>
    have before := cell accept perm visit
    exact before.append (.wrapper before.next tail)

theorem proofs {log result} (accept : Contains child (Decoder ctx)) (text : Text ctx)
    (g : Rights ctx s) (h : Proofs.Run ctx.place l v u p ys s log result t) :
    Flow ctx child s (rows id log) t := by
  refine traversal (loop := Proofs.traversal ctx.place l v u p ys) ?_ (fun {_ _ _} last => last.1) g h
  intro ps s r y t step perm
  change Proofs.Step ctx.place l v u p ys ps s r y t at step
  cases step with
  | more visit _ tail _ | bad visit _ tail _ =>
    have head := Flow.wrapper (child := child) perm visit.guardPath
    have before := head.append (point accept text head.next visit.segment)
    simp only [visits,List.append_assoc]
    simpa only [List.append_assoc] using before.append (.wrapper before.next tail)

theorem keyStep {r key} (accept : Contains child (Decoder ctx)) (text : Text ctx)
    (g : Rights ctx s) (h : Commitments.Step ctx.place l v u p s r key t) :
    Flow ctx child s (keyEvents r) t := by
  cases h with
  | more visit _ tail _ _ =>
    have head := Flow.wrapper (child := child) g visit.guardPath
    have before := head.append (point accept text head.next visit.segment)
    simpa only [keyEvents,List.append_assoc] using before.append (spill accept before.next tail)
  | bad visit _ tail _ _ =>
    have head := Flow.wrapper (child := child) g visit.guardPath
    have before := head.append (point accept text head.next visit.segment)
    simpa only [keyEvents,List.append_assoc] using before.append (.wrapper before.next tail)

theorem keys {j result} (accept : Contains child (Decoder ctx)) (text : Text ctx)
    (g : Rights ctx s) (h : Commitments.Loop ctx.place l v u s j result t) :
    Flow ctx child s (journal j) t := by
  have reach {rs p w} (prev : Commitments.Reach ctx.place l v u s rs p w) :
      Flow ctx child s (rs.flatMap keyEvents) w := by
    induction prev with
    | init => exact .nil g
    | append _ step ih =>
      rw [List.flatMap_append,List.flatMap_singleton]
      exact ih.append (keyStep accept text ih.next step)
  cases h with
  | complete prev _ tail =>
    have before := reach prev
    exact before.append (.wrapper before.next tail)
  | error prev step =>
    have before := reach prev
    simp only [journal,List.append_nil,List.flatMap_append,List.flatMap_singleton]
    exact before.append (keyStep accept text before.next step)


#print axioms traversal
#print axioms cells
#print axioms proofs
#print axioms keyStep
#print axioms keys
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
