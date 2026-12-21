import Proofs.KzgBatchImages.CellParsing
import Proofs.KzgRecoverCellsAndKzgProofs.Result

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs
open Crypto.Reference.KzgCellIndices
open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals recoverCellsAndKzgProofs
  recoverPolynomialcoeff cellsOfExtendedEvaluations fftG1)
open EthLib.Cryptography.Kzg.BitReversal (bitReversalPermutation)
open EthLib.Cryptography.Kzg.Constants (CELLS_PER_EXT_BLOB)
open EthLib.Cryptography.Bls (Fr)
open BatchResult
open ComputeVerifyCellKzgProofBatchChallenge (fields cells_complete cells_rejected)

structure Ready (v : Input) : Prop where
  space : required 0 ≤ v.capacity
  lengths : v.cells.size = v.indices.length
  lo : 64 ≤ v.indices.length
  hi : v.indices.length ≤ 128
  valid : check v.indices = .ok
  ordered : badOrder (v.indices.map indexValue) = false

def Canonical (v : Input) := ∀ i : Fin v.cells.size, BlobToPoly.status (fields v.cells[i.val]) = 0

theorem cell_error {v : Input} (h : Ready v) (bad : ¬ Canonical v) : reference v = (10,none) := by
  obtain ⟨i,err⟩ := not_forall.mp bad
  obtain ⟨e,fail⟩ := cells_rejected _ i err
  have valid := h.valid
  rw [check_upstream] at valid
  have ok : upstreamRejects v.indices = false := by
    cases hh : upstreamRejects v.indices <;> simp_all
  unfold upstreamRejects at ok
  have order := h.ordered
  rw [badOrder_upstream] at order
  have few : ¬ (v.indices.map indexValue).toArray.size < CELLS_PER_EXT_BLOB / 2 := by
    rw [List.size_toArray,List.length_map]
    exact Nat.not_lt.mpr h.lo
  have many : ¬ (v.indices.map indexValue).toArray.size > CELLS_PER_EXT_BLOB := by
    rw [List.size_toArray,List.length_map]
    exact Nat.not_lt.mpr h.hi
  rw [reference, run, if_neg (Nat.not_lt.mpr h.space), recoverCellsAndKzgProofs,
      if_neg (by simp [h.lengths]), if_neg few, if_neg many, if_neg (by rw [ok]; decide),
      if_neg (by rw [order]; decide)]
  simp only [fail,bind,Except.bind,pure,Except.pure,BatchImages.CellParsing.invalid fail]

theorem output_sizes (v : Input) (coeff : Vector Fr 4096) :
    (output v coeff).1.size = 128 ∧ (output v coeff).2.size = 128 := by
  simp only [output,cellsOfExtendedEvaluations,Array.size_map,Array.size_range,Fk20.proofs,
    bitReversalPermutation,Array.size_ofFn]
  refine ⟨rfl,?_⟩
  unfold fftG1
  split
  · rw [Vector.size_toArray,Fk20.padded_size]
    rfl
  exact Fk20.padded_size _ _

/-- The inputs to the last call are determined by the decoded cells, including
when there are no missing cells. -/
def Recovered (v : Input) (coeff : Vector Fr 4096) : Prop :=
  ∃ es : Array CosetEvals, v.cells.mapM cellToCosetEvals = .ok es ∧
    recoverPolynomialcoeff (v.indices.map indexValue).toArray es = .ok coeff.toArray

theorem Recovered.unique {v : Input} {x y : Vector Fr 4096}
    (hx : Recovered v x) (hy : Recovered v y) : x = y := by
  obtain ⟨a,ha,px⟩ := hx
  obtain ⟨b,hb,py⟩ := hy
  cases Except.ok.inj (ha.symm.trans hb)
  have eq := Except.ok.inj (px.symm.trans py)
  cases x
  cases y
  cases eq
  rfl

instance (v : Input) : Decidable (Canonical v) := by unfold Canonical; infer_instance

def status (v : Input) : BitVec 64 :=
  if v.capacity < required 0 then 1
    else if v.cells.size ≠ v.indices.length then 15
    else if v.indices.length < 64 then 19
    else if 128 < v.indices.length then 20
    else if check v.indices = .cellIndex then 16
    else if badOrder (v.indices.map indexValue) then 18
    else if Canonical v then 0 else 10

theorem exits (v : Input) :
    (reference v).1 = status v ∧
    (if status v = 0 then
      Ready v ∧ Canonical v ∧ ∃ coeff, Recovered v coeff ∧
        reference v = (0,some (output v coeff)) ∧
        (output v coeff).1.size = 128 ∧ (output v coeff).2.size = 128
     else (reference v).2 = none) := by
  unfold status
  split
  · rename_i short
    rw [show reference v = (1,none) from BatchResult.short _ short]
    simp
  rename_i room
  have space := Nat.le_of_not_lt room
  split
  · rename_i bad
    rw [mismatch v space bad]
    simp
  rename_i equal
  have lengths := Classical.byContradiction equal
  split
  · rename_i few
    rw [count_error v space lengths (.inl few),if_pos few]
    simp
  rename_i lo
  split
  · rename_i many
    rw [count_error v space lengths (.inr many),if_neg lo]
    simp
  rename_i hi
  have lower := Nat.le_of_not_lt lo
  have upper := Nat.le_of_not_lt hi
  split
  · rename_i bad
    rw [invalid_index v space lengths lower upper bad]
    simp
  rename_i good
  have valid : check v.indices = .ok := by cases h : check v.indices <;> simp_all
  split
  · rename_i bad
    rw [order_error v space lengths lower upper valid bad]
    simp
  rename_i ordered
  have h : Ready v := ⟨space,lengths,lower,upper,valid,Bool.eq_false_iff.mpr ordered⟩
  split
  · rename_i canonical
    obtain ⟨es,ok⟩ := cells_complete v.cells canonical
    obtain ⟨coeff,poly,result⟩ := reference_fk20 v space lengths lower upper valid h.ordered es ok
    rw [if_pos rfl]
    exact ⟨congrArg Prod.fst result,h,canonical,coeff,⟨es,ok,poly⟩,result,output_sizes v coeff⟩
  · rename_i bad
    rw [cell_error h bad]
    simp

#print axioms cell_error
#print axioms Recovered.unique
#print axioms output_sizes
#print axioms exits
end Crypto.Kzg.RecoverCellsAndKzgProofs
