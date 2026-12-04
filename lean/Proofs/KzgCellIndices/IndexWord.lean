import Reference.KzgCellIndices
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.KzgCellIndices

open Crypto.Reference.KzgCellIndices

/-- Bridge from a native little-endian load to the reference's byte codec. -/
def encodeIndex (word : BitVec 64) : IndexBytes :=
  EthLib.Base.ByteOrder.toLE 8 word.toNat

@[simp] theorem indexValue_encode (word : BitVec 64) :
    indexValue (encodeIndex word) = word.toNat := by
  change EthLib.Base.ByteOrder.ofLE (EthLib.Base.ByteOrder.toLE 8 word.toNat) = word.toNat
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt word.isLt

/-- Input words in address order, including the suffix after an invalid index. -/
def inputs (readWord : BitVec 64 → BitVec 64) (ptr : BitVec 64) (n : Nat) : List IndexBytes :=
  (List.range n).map fun i => encodeIndex (readWord (ptr + BitVec.ofNat 64 (8 * i)))

@[simp] theorem inputs_length (readWord : BitVec 64 → BitVec 64) (ptr : BitVec 64) (n : Nat) :
    (inputs readWord ptr n).length = n := by simp [inputs]

theorem inputs_succ (readWord : BitVec 64 → BitVec 64) (ptr : BitVec 64) (n : Nat) :
    inputs readWord ptr (n + 1) =
      encodeIndex (readWord ptr) :: inputs readWord (ptr + 8) n := by
  rw [inputs, List.range_succ_eq_map]
  simp only [List.map_cons, Nat.mul_zero, show BitVec.ofNat 64 0 = 0 from rfl, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
    apply congrArg (encodeIndex ∘ readWord)
    exact (congrArg (ptr + ·) (BitVec.add_comm (BitVec.ofNat 64 (8 * i)) 8#64)).trans
      (BitVec.add_assoc ptr 8#64 (BitVec.ofNat 64 (8 * i))).symm

@[simp] theorem inputs_isEmpty (readWord : BitVec 64 → BitVec 64) (ptr : BitVec 64) (n : Nat) :
    (inputs readWord ptr n).isEmpty = decide (n = 0) := by
  cases n with
  | zero => rfl
  | succ n => rw [inputs_succ]; rfl

/-- A nonempty input has an actual readable extent. Empty invocations can
    return without a valid or aligned input pointer. -/
structure InputExtent (ptr : BitVec 64) (n : Nat) : Prop where
  naturalLength : n < 2 ^ 64
  withinAddressSpace : n ≠ 0 → ptr.toNat + 8 * n ≤ 2 ^ 64
  aligned : n ≠ 0 → ptr.toNat % 8 = 0

theorem count_successor (n : Nat) (count : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n ∧
      (BitVec.ofNat 64 (n + 1) ≠ 0#64) ∧
      (BitVec.ofNat 64 n = 0#64 ↔ n = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · intro atZero
    have natural := congrArg BitVec.toNat atZero
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt count, BitVec.toNat_zero] at natural
    omega
  · constructor
    · intro atZero
      have natural := congrArg BitVec.toNat atZero
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
        BitVec.toNat_zero] using natural
    · rintro rfl
      rfl

end Crypto.KzgCellIndices
