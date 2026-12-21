import Proofs.KzgRecoverCellsAndKzgProofs.Layout
import Proofs.KzgCellIndices.IndexWord

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Examples
open Crypto.Baseline (Region)
open Crypto.KzgCellIndices (encodeIndex indexValue_encode)
open Crypto.Reference.KzgCellIndices
open EthLib.Cryptography.Kzg (TrustedSetup Cell cellToCosetEvals bytesToBlsFields fieldElementBytes
  bytesToBlsField)
open BatchResult (required)

def layout : Layout :=
  ⟨0x100000,⟨⟨0x300000,2048⟩,32⟩,⟨⟨0x310000,0x50000⟩,40⟩,0x400000,0x700000,0x750000⟩

private theorem before {l r : Region} (h : l.base.toNat + l.bytes ≤ r.base.toNat) :
    l.Disjoint r := by
  rintro q ⟨⟨_,hi⟩,lo,_⟩
  exact Nat.not_lt.mpr (h.trans lo) hi

local instance (r : Region) : Decidable r.Valid := by unfold Region.Valid; infer_instance

theorem valid (v : Input) (ni : v.indices.length ≤ 129) (nc : v.cells.size ≤ 129)
    (lo : 8 ≤ v.capacity) (hi : v.capacity ≤ required 0) : layout.Valid v := by
  change v.capacity ≤ 2097152 at hi
  refine ⟨by decide,⟨by decide,by decide,by decide,by decide,by decide,?_⟩,
    ⟨by decide,by decide,by decide,by decide,by decide,?_⟩,?_,lo,by omega,
    by decide,by decide,by decide,by decide,by decide,by decide,before (by decide),
    before ?_,before ?_,?_⟩
  · change 32 + 8 * v.indices.length ≤ 2048
    omega
  · change 40 + 2048 * v.cells.size ≤ 327680
    omega
  · change 4194304 + v.capacity ≤ 2^64
    omega
  · change 4194304 + v.capacity ≤ 7340032
    omega
  · change 4194304 + v.capacity ≤ 7667712
    omega
  · intro i
    cases i <;> exact ⟨before (by change _ ≤ 4194304; decide),before (by decide),before (by decide)⟩

def zeroCell : Cell := Vector.replicate _ 0

theorem zero_parsed : ∃ es, cellToCosetEvals zeroCell = .ok es := by
  unfold cellToCosetEvals bytesToBlsFields
  apply BatchImages.CellParsing.complete
  intro i _
  have bytes : fieldElementBytes (k := 64) zeroCell i = Vector.replicate 32 0 := by
    apply Vector.ext
    intro j hj
    rw [fieldElementBytes,Vector.getElem_ofFn,zeroCell,Vector.getElem_replicate]
    erw [Vector.getElem_replicate]
  change ∃ y, (bytesToBlsField (fieldElementBytes (k := 64) zeroCell i)).mapError
    (fun _ => EthLib.Cryptography.Kzg.KzgError.invalidFieldElement (some i.val)) = .ok y
  rw [bytes]
  have ok : (bytesToBlsField (Vector.replicate 32 0)).isOk = true := by decide +kernel
  cases h : bytesToBlsField (Vector.replicate 32 0) with
  | error => rw [h] at ok; contradiction
  | ok x => exact ⟨x,rfl⟩

private theorem sorted {xs : List Nat} (h : xs.Pairwise (· < ·)) : badOrder xs = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b tail =>
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
      have lt := first b List.mem_cons_self
      rw [badOrder,ih rest]
      simp [Nat.not_le.mpr lt]

/-- One padded layout works for every admissible count, including both
boundaries. These calls reach FK20 with actual, canonical cell bytes. -/
theorem success (setup : TrustedSetup) (n : Nat) (lo : 64 ≤ n) (hi : n ≤ 128) :
    ∃ v : Input, v.setup = setup ∧ v.indices.length = n ∧ layout.Valid v ∧
      (layout.child v).Valid ∧ ∃ coeff, Recovered v coeff ∧ reference v = (0,some (output v coeff)) := by
  let indices := (List.range n).map fun i => encodeIndex (BitVec.ofNat 64 i)
  let v : Input := ⟨setup,indices,Array.replicate n zeroCell,required 0⟩
  have len : v.indices.length = n := by simp [v,indices]
  have count : v.cells.size = n := Array.size_replicate ..
  have values : v.indices.map indexValue = List.range n := by
    simp only [v,indices,List.map_map]
    refine Eq.trans ?_ (List.map_id (List.range n))
    apply List.map_congr_left
    intro i hit
    have bound := List.mem_range.mp hit
    simp
    omega
  have accepted : check v.indices = .ok := by
    rw [check_upstream,upstreamRejects,values,List.any_toArray]
    split
    · rename_i fail
      obtain ⟨i,mem,bad⟩ := List.any_eq_true.mp fail
      have bound := List.mem_range.mp mem
      have high : 128 ≤ i := of_decide_eq_true bad
      omega
    rfl
  have order : badOrder (v.indices.map indexValue) = false := by
    rw [values]
    exact sorted List.pairwise_lt_range
  have parsed : ∃ es, v.cells.mapM cellToCosetEvals = .ok es := by
    apply BatchImages.CellParsing.complete
    intro c hc
    have eq : c = zeroCell := (Array.mem_replicate.mp hc).2
    rw [eq]
    exact zero_parsed
  have ok := valid v (by omega) (by omega) (by decide : 8 ≤ required 0) (Nat.le_refl _)
  obtain ⟨es,he⟩ := parsed
  obtain ⟨coeff,poly,result⟩ := reference_fk20 v (Nat.le_refl _) (count.trans len.symm)
    (by omega) (by omega) accepted order es he
  exact ⟨v,rfl,len,ok,(ok.fk20 (Nat.le_refl _)).1,coeff,⟨es,he,poly⟩,result⟩

#print axioms zero_parsed
#print axioms valid
#print axioms success
end Crypto.Kzg.RecoverCellsAndKzgProofs.Examples
