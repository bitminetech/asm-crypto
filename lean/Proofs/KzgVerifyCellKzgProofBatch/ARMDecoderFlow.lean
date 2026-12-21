import Proofs.KzgVerifyCellKzgProofBatch.ARMDecoder

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
open Crypto.ARM64.Imported (InstructionObservation)
open Arm64 (State)
open Entrance.Blocks (Path)
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)

variable {ctx : Context} {child : Extension ctx} {s t u w : State} {v : Input} {l : Layout}
    {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

theorem Flow.nil (g : Rights ctx s) : Flow ctx child s [] s := by
  refine ⟨.of_full (Crypto.AES128CTR.ARM64.RegisterFrame.refl _ _),g,by simp,?_⟩
  intro env fp tick x cpu mem
  exact ⟨x,.wrapper (.nil _ _),cpu,mem⟩

abbrev Row := RowTrace InstructionObservation InstructionObservation
def visits (r : Row) := r.test ++ r.args ++ r.body ++ r.tail
def keyEvents (r : Commitments.Round) := r.test ++ r.args ++ r.body ++ r.tail

theorem traversal {α : Type} {loop : ValidationLoop State InstructionObservation InstructionObservation α}
    {n log result}
    (step : ∀ {ys s r y t}, loop.step ys s r y t → Rights ctx s → Flow ctx child s (visits r) t)
    (exitPath : ∀ {s xs t}, loop.exitPath s xs t → Path ctx.place s xs t)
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

theorem proofs {log result} (accept : Contains child (Decoder ctx))
    (g : Rights ctx s) (h : Proofs.Run ctx.place l v u p ys s log result t) :
    Flow ctx child s (rows id log) t := by
  refine traversal (loop := Proofs.traversal ctx.place l v u p ys) ?_ (fun {_ _ _} last => last.1) g h
  intro ps s r y t step perm
  change Proofs.Step ctx.place l v u p ys ps s r y t at step
  cases step with
  | more visit _ tail _ | bad visit _ tail _ =>
    have head := Flow.wrapper (child := child) perm visit.guardPath
    have before := head.append (point accept head.next visit.segment)
    simp only [visits,List.append_assoc]
    simpa only [List.append_assoc] using before.append (.wrapper before.next tail)

theorem keyStep {r key} (accept : Contains child (Decoder ctx))
    (g : Rights ctx s) (h : Commitments.Step ctx.place l v u p s r key t) :
    Flow ctx child s (keyEvents r) t := by
  cases h with
  | more visit _ tail _ _ | bad visit _ tail _ _ =>
    have head := Flow.wrapper (child := child) g visit.guardPath
    have before := head.append (point accept head.next visit.segment)
    simpa only [keyEvents,List.append_assoc] using before.append (.wrapper before.next tail)

theorem keys {j result} (accept : Contains child (Decoder ctx))
    (g : Rights ctx s) (h : Commitments.Loop ctx.place l v u s j result t) :
    Flow ctx child s (journal j) t := by
  have reach {rs p w} (prev : Commitments.Reach ctx.place l v u s rs p w) :
      Flow ctx child s (rs.flatMap keyEvents) w := by
    induction prev with
    | init => exact .nil g
    | append _ step ih =>
      rw [List.flatMap_append,List.flatMap_singleton]
      exact ih.append (keyStep accept ih.next step)
  cases h with
  | complete prev _ tail =>
    have before := reach prev
    exact before.append (.wrapper before.next tail)
  | error prev step =>
    have before := reach prev
    simp only [journal,List.append_nil,List.flatMap_append,List.flatMap_singleton]
    exact before.append (keyStep accept before.next step)

#print axioms Flow.nil
#print axioms traversal
#print axioms cells
#print axioms proofs
#print axioms keyStep
#print axioms keys
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
