import Reference.KzgRecoverCellsAndKzgProofs

set_option autoImplicit false
namespace Crypto.Kzg.RecoverCellsAndKzgProofs
open BatchResult
open Crypto.Reference.KzgCellIndices
open EthLib.Cryptography.Kzg (recoverCellsAndKzgProofs)
open EthLib.Cryptography.Kzg.Constants (CELLS_PER_EXT_BLOB)

/-- The native loop starts at the second index and compares unsigned adjacent words. -/
def badOrder : List Nat → Bool
  | a :: b :: tail => decide (b ≤ a) || badOrder (b :: tail)
  | _ => false

theorem badOrder_zip (xs : List Nat) :
    badOrder xs = (xs.zip (xs.drop 1)).any (fun (a,b) => decide (b ≤ a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs => simp [badOrder, show badOrder (b :: xs) = _ from ih, List.zip]

theorem badOrder_upstream (xs : List Nat) :
    badOrder xs = (xs.toArray.zip (xs.toArray.extract 1)).any (fun (a,b) => decide (b ≤ a)) := by
  rw [badOrder_zip, ← Array.any_toList]
  simp
  rw [← List.length_tail, List.take_length]

theorem order_error (v : Input) (space : required 0 ≤ v.capacity)
    (lengths : v.cells.size = v.indices.length)
    (lo : 64 ≤ v.indices.length) (hi : v.indices.length ≤ 128)
    (valid : check v.indices = .ok) (bad : badOrder (v.indices.map indexValue) = true) :
    reference v = (18, none) := by
  rw [check_upstream] at valid
  have ok : upstreamRejects v.indices = false := by
    cases h : upstreamRejects v.indices <;> simp_all
  rw [badOrder_upstream] at bad
  have full : CELLS_PER_EXT_BLOB = 128 := rfl
  have half : CELLS_PER_EXT_BLOB / 2 = 64 := rfl
  have few : ¬ (v.indices.map indexValue).toArray.size < CELLS_PER_EXT_BLOB / 2 := by
    simpa only [half, List.size_toArray, List.length_map, Nat.not_lt] using lo
  have many : ¬ (v.indices.map indexValue).toArray.size > CELLS_PER_EXT_BLOB := by
    simpa only [full, List.size_toArray, List.length_map, gt_iff_lt, Nat.not_lt] using hi
  unfold upstreamRejects at ok
  rw [reference, run, if_neg (Nat.not_lt.mpr space), recoverCellsAndKzgProofs,
      if_neg (by simp [lengths]), if_neg few, if_neg many, if_neg (by rw [ok]; decide), if_pos bad]
  rfl

#print axioms badOrder_upstream
#print axioms order_error

end Crypto.Kzg.RecoverCellsAndKzgProofs
