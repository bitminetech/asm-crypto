import Proofs.KzgRecoverCellsAndKzgProofs.Order

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs
open Crypto.Reference.KzgCellIndices
open EthLib.Cryptography.Kzg (addPolynomialcoeff multiplyPolynomialcoeff vanishingPolynomialcoeff
  PolynomialCoeff constructVanishingPolynomial)
open EthLib.Cryptography.Kzg.Constants
open EthLib.Cryptography.Kzg.BitReversal (reverseBits reverseBits_lt)
open EthLib.Cryptography.Kzg (computeRootsOfUnity size_computeRootsOfUnity)
open EthLib.Cryptography.Bls (Fr)

theorem ascending (xs : List Nat) (valid : badOrder xs = false) : xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b tail =>
      have step : a < b ∧ badOrder (b :: tail) = false := by simpa [badOrder] using valid
      have rest := ih step.2
      refine .cons ?_ rest
      intro c hc
      rcases List.mem_cons.mp hc with rfl | later
      · exact step.1
      · exact Nat.lt_trans step.1 ((List.pairwise_cons.mp rest).1 c later)

private theorem length_le {xs ys : List Nat} (nodup : xs.Nodup)
    (inside : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nodup
    have member := inside x List.mem_cons_self
    have bound := ih (ys := ys.erase x) rest (by
      intro y hy
      have ne : y ≠ x := by intro eq; subst y; exact fresh hy
      exact (List.mem_erase_of_ne ne).mpr (inside y (List.mem_cons_of_mem _ hy)))
    have pos := List.length_pos_of_mem member
    rw [List.length_erase_of_mem member] at bound
    rw [List.length_cons]
    omega

def missing (xs : List Nat) :=
  (Array.range CELLS_PER_EXT_BLOB).filter fun i => !xs.toArray.contains i

theorem missing_count (xs : List Nat) (valid : badOrder xs = false)
    (range : ∀ i ∈ xs, i < 128) : (missing xs).size + xs.length = 128 := by
  let kept := (List.range 128).filter fun i => xs.contains i
  have same : ∀ i, i ∈ kept ↔ i ∈ xs := by
    intro i
    simp [kept]
    exact fun h => range i h
  have a := length_le ((ascending xs valid).imp (fun h => Nat.ne_of_lt h) : xs.Nodup)
    (ys := kept) fun i => (same i).mpr
  have b := length_le (List.Pairwise.filter _ List.nodup_range : kept.Nodup)
    (ys := xs) fun i => (same i).mp
  have parts := (List.filter_append_perm (fun i => xs.contains i) (List.range 128)).length_eq
  rw [List.length_append, List.length_range] at parts
  unfold missing
  rw [← Array.length_toList, Array.toList_filter, Array.toList_range]
  simp only [List.contains_toArray, show CELLS_PER_EXT_BLOB = 128 from rfl]
  unfold kept at a b
  omega

theorem valid_missing (indices : List IndexBytes) (lo : 64 ≤ indices.length)
    (valid : check indices = .ok) (order : badOrder (indices.map indexValue) = false) :
    (missing (indices.map indexValue)).size ≤ 64 := by
  have count := missing_count (indices.map indexValue) order (by
    intro i hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
    unfold check at valid
    split at valid
    · rename_i all
      exact of_decide_eq_true (List.all_eq_true.mp all b hb)
    · contradiction)
  rw [List.length_map] at count
  omega

private theorem sum_size (a b : PolynomialCoeff) :
    (addPolynomialcoeff a b).size = max a.size b.size := by
  unfold addPolynomialcoeff
  by_cases h : a.size ≥ b.size
  · simp only [if_pos h, Array.size_ofFn, Nat.max_eq_left h]
  · simp only [if_neg h, Array.size_ofFn, Nat.max_eq_right (by omega : a.size ≤ b.size)]

private def addTerm (p : PolynomialCoeff) (x : Fr) (r : PolynomialCoeff) (i : Fin p.size) :=
  addPolynomialcoeff r (Array.replicate i.val Fr.zero ++ #[-x, Fr.one].map (· * p[i]))

private theorem terms_size (p : PolynomialCoeff) (x : Fr) (is : List (Fin p.size))
    (r : PolynomialCoeff) (bound : r.size ≤ p.size + 1) :
    (is.foldl (addTerm p x) r).size ≤ p.size + 1 := by
  induction is generalizing r with
  | nil => exact bound
  | cons i is ih =>
    apply ih
    simp only [addTerm, sum_size, Array.size_append, Array.size_replicate, Array.size_map]
    have two : #[-x,Fr.one].size = 2 := rfl
    rw [two]
    omega

private theorem linear_factor (p : PolynomialCoeff) (x : Fr) (small : p.size ≤ 64) :
    ∃ q, multiplyPolynomialcoeff p #[-x,Fr.one] = .ok q ∧ q.size ≤ p.size + 1 := by
  rw [multiplyPolynomialcoeff, if_neg (by
    change ¬ p.size + 2 > 8192
    omega)]
  refine ⟨(Array.finRange p.size).foldl (addTerm p x) #[Fr.zero],rfl,?_⟩
  rw [← Array.foldl_toList]
  exact terms_size _ _ _ _ (by simp)

private theorem factors (xs : List Fr) (p : PolynomialCoeff) (bound : p.size + xs.length ≤ 65) :
    ∃ q, xs.foldlM (fun acc x => multiplyPolynomialcoeff acc #[-x,Fr.one]) p = .ok q ∧
      q.size ≤ p.size + xs.length := by
  induction xs generalizing p with
  | nil => exact ⟨p,rfl,by simp⟩
  | cons x xs ih =>
    rw [List.length_cons] at bound ⊢
    obtain ⟨r,hr,rs⟩ := linear_factor p x (by omega)
    obtain ⟨q,hq,qs⟩ := ih r (by omega)
    rw [List.foldlM_cons, hr]
    exact ⟨q,hq,by omega⟩

theorem short_polynomial (xs : Array Fr) (small : xs.size ≤ 64) :
    ∃ p, vanishingPolynomialcoeff xs = .ok p ∧ p.size ≤ 65 := by
  have h : #[Fr.one].size + xs.toList.length ≤ 65 := by simp; omega
  obtain ⟨p,hp,ps⟩ := factors xs.toList #[Fr.one] h
  rw [vanishingPolynomialcoeff, ← Array.foldlM_toList]
  exact ⟨p,hp,Nat.le_trans ps h⟩

theorem zero_polynomial (indices : List IndexBytes) (lo : 64 ≤ indices.length)
    (valid : check indices = .ok) (order : badOrder (indices.map indexValue) = false) :
    ∃ p, constructVanishingPolynomial (missing (indices.map indexValue)) = .ok p ∧
      p.size = 8192 := by
  let ms := missing (indices.map indexValue)
  have few : ms.size ≤ 64 := valid_missing indices lo valid order
  have full : CELLS_PER_EXT_BLOB = 128 := rfl
  change ∃ p, constructVanishingPolynomial ms = .ok p ∧ p.size = 8192
  rw [constructVanishingPolynomial, if_neg (by rw [full]; omega)]
  let table := computeRootsOfUnity CELLS_PER_EXT_BLOB
  let roots := ms.map fun i => table[reverseBits i CELLS_PER_EXT_BLOB]'(by
    unfold table
    rw [size_computeRootsOfUnity]
    exact reverseBits_lt _ (by decide))
  have small : roots.size ≤ 64 := by unfold roots; rw [Array.size_map]; exact few
  obtain ⟨q,hq,_⟩ := short_polynomial roots small
  dsimp only
  rw [hq]
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  exact ⟨_, rfl, Array.size_ofFn ..⟩

#print axioms zero_polynomial
#print axioms valid_missing
#print axioms short_polynomial
end Crypto.Kzg.RecoverCellsAndKzgProofs
