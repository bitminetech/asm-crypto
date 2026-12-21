import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Pack
import Reference.KzgBatchResult

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace Crypto.Kzg.BatchImages.CellParsing
open EthLib.Cryptography.Kzg (KzgError Cell cellToCosetEvals)
open ComputeVerifyCellKzgProofBatchChallenge (fields parser cells_complete cells_rejected)
open BatchResult (errorCode)

variable {α β : Type} {f : α → Except KzgError β} {xs : Array α} {ys : Array β} {e : KzgError}

private theorem list_failure {items : List α} (bad : items.mapM f = .error e) :
    ∃ x ∈ items, f x = .error e := by
  induction items with
  | nil => cases bad
  | cons x tail ih =>
    rw [List.mapM_cons] at bad
    cases h : f x <;> rw [h] at bad
    · cases bad
      exact ⟨x, by simp, h⟩
    cases ht : tail.mapM f <;> rw [ht] at bad
    · cases bad
      obtain ⟨y,hy,err⟩ := ih ht
      exact ⟨y,List.mem_cons_of_mem _ hy,err⟩
    cases bad

theorem failure (bad : xs.mapM f = .error e) : ∃ x ∈ xs, f x = .error e := by
  rw [Array.mapM_eq_mapM_toList] at bad
  cases h : xs.toList.mapM f <;> rw [h] at bad
  · cases bad
    simpa using list_failure h
  cases bad

theorem complete (good : ∀ x ∈ xs, ∃ y, f x = .ok y) : ∃ out, xs.mapM f = .ok out := by
  cases h : xs.mapM f with
  | ok out => exact ⟨out,rfl⟩
  | error err =>
    obtain ⟨x,hx,bad⟩ := failure h
    obtain ⟨y,ok⟩ := good x hx
    rw [ok] at bad
    contradiction

theorem source (ok : xs.mapM f = .ok ys) {y : β} (mem : y ∈ ys) :
    ∃ x ∈ xs, f x = .ok y := by
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem mem
  obtain ⟨len, each⟩ := ComputeVerifyCellKzgProofBatchChallenge.array_success f xs ys ok
  have bound : i < xs.size := hi.trans_eq len
  exact ⟨xs[i],Array.getElem_mem bound,each i bound hi⟩

theorem invalid {cells : Array Cell} (bad : cells.mapM cellToCosetEvals = .error e) :
    errorCode e = 10 := by
  obtain ⟨cell,_,err⟩ := failure bad
  have h := parser cell
  rw [err, BlobToPoly.prefixOutcome] at h
  split at h <;> cases h
  rfl

/-- Each cell is a separate 64-field call. A failure in any row has the same
status, regardless of the contents of later rows. -/
theorem classify (cells : Array Cell) :
    ((∀ i : Fin cells.size, BlobToPoly.status (fields cells[i.val]) = 0) ∧
      ∃ es, cells.mapM cellToCosetEvals = .ok es) ∨
    ((∃ i : Fin cells.size, BlobToPoly.status (fields cells[i.val]) ≠ 0) ∧
      ∃ err, cells.mapM cellToCosetEvals = .error err ∧ errorCode err = 10) := by
  by_cases good : ∀ i : Fin cells.size, BlobToPoly.status (fields cells[i.val]) = 0
  · exact .inl ⟨good,cells_complete _ good⟩
  obtain ⟨i,bad⟩ := not_forall.mp good
  obtain ⟨err,h⟩ := cells_rejected _ i bad
  exact .inr ⟨⟨i,bad⟩,err,h,invalid h⟩

#print axioms classify
#print axioms source
#print axioms complete
end Crypto.Kzg.BatchImages.CellParsing
