import Proofs.KzgRecoverCellsAndKzgProofs.ARMDecoder

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
open Crypto.ARM64.Imported (InstructionObservation)
open Arm64 (State)
open Entrance.Blocks (Path)
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Crypto.Kzg.VerifyCellKzgProofBatch (RowTrace ValidationLoop)
open Entrance

variable {ctx : Context} {child : Extension ctx} {s t u w : State} {v : Input} {l : Layout}
    {ys : List CosetEvals} {ps : List KZGProof}

theorem Flow.nil (g : Rights ctx s) : Flow ctx child s [] s := by
  refine ⟨.of_full (Crypto.AES128CTR.ARM64.RegisterFrame.refl _ _),g,by simp,?_⟩
  intro env fp tick x cpu mem
  exact ⟨x,.wrapper (.nil _ _),cpu,mem⟩

abbrev Row := RowTrace InstructionObservation InstructionObservation
def visits (r : Row) := r.test ++ r.args ++ r.body ++ r.tail

theorem traversal {α : Type} {loop : ValidationLoop State InstructionObservation InstructionObservation α}
    {n log result}
    (step : ∀ {ys s r y t}, loop.step ys s r y t → Rights ctx s → Flow ctx child s (visits r) t)
    (exitPath : ∀ {s xs t}, loop.exitPath s xs t → Path ctx.place s xs t)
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
  | more visit tail _ | bad visit tail _ _ _ =>
    have before := cell accept perm visit
    exact before.append (.wrapper before.next tail)

#print axioms traversal
#print axioms cells
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
