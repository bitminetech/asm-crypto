import Proofs.KzgRecoverCellsAndKzgProofs.Data
import Proofs.KzgRecoverCellsAndKzgProofs.Outcome
import Proofs.KzgBatchImages.IndexInput

set_option autoImplicit false
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending
open Crypto.Reference.KzgCellIndices
open Crypto.Kzg.BatchImages.IndexCheck (Request Stored data)
open Crypto.Baseline (Address)

def remaining (v : Input) (i : Nat) := badOrder ((v.indices.map indexValue).drop i)

def descends (v : Input) (i : Nat) :=
  ((v.indices.map indexValue)[i+1]?.getD 0) ≤ ((v.indices.map indexValue)[i]?.getD 0)

instance (v : Input) (i : Nat) : Decidable (descends v i) := by
  unfold descends
  infer_instance

theorem orderStep {v : Input} {i : Nat} (more : i+1 < v.indices.length) :
    remaining v i = (decide (descends v i) || remaining v (i+1)) := by
  let xs := v.indices.map indexValue
  have one : i < xs.length := by simp [xs]; omega
  have two : i+1 < xs.length := by simpa [xs] using more
  change badOrder (xs.drop i) =
    (decide ((xs[i+1]?.getD 0) ≤ (xs[i]?.getD 0)) || badOrder (xs.drop (i+1)))
  rw [List.drop_eq_getElem_cons one,List.drop_eq_getElem_cons two,
      List.getElem?_eq_getElem one,List.getElem?_eq_getElem two]
  rfl

theorem orderDone {v : Input} {i : Nat} (done : v.indices.length ≤ i+1) :
    remaining v i = false := by
  have h : ((v.indices.map indexValue).drop i).length ≤ 1 := by
    simp only [List.length_drop,List.length_map]; omega
  unfold remaining
  generalize (v.indices.map indexValue).drop i = xs at *
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons => simp at h

theorem readPair {l : Layout} {v : Input} {m : Arm64.Memory} {i : Nat}
    (h : l.Contents v m) (more : i + 1 < v.indices.length) :
    let p := data l.indices (.recover v) + BitVec.ofNat 64 (8 * (i+1))
    (m.read64 p).toNat ≤ (m.read64 (p - 8#64)).toNat ↔ descends v i := by
  have a := h.data.indicesStored.words ⟨i,by change i < v.indices.length; omega⟩
  have b := h.data.indicesStored.words ⟨i+1,more⟩
  have prev (x : Address) :
      x + BitVec.ofNat 64 (8 * (i+1)) - 8#64 = x + BitVec.ofNat 64 (8 * i) := by
    rw [Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_sub_cancel]
  dsimp only
  rw [prev,b,a]
  simp [descends, List.getElem?_eq_getElem more,
    List.getElem?_eq_getElem (show i < v.indices.length by omega),Request.indices]

theorem finish {v : Input} (h : (Request.recover v).Continue) :
    (remaining v 0 = true → reference v = (18,none)) ∧
    (remaining v 0 = false → Ready v) := by
  obtain ⟨space,lengths,lo,hi,ok⟩ := h
  exact ⟨order_error v space lengths lo hi ok, fun ordered => ⟨space,lengths,lo,hi,ok,ordered⟩⟩

#print axioms orderStep
#print axioms orderDone
#print axioms readPair
#print axioms finish
end Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending
