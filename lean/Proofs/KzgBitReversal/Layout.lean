import Proofs.KzgBitReversal.Permutation
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.KzgBitReversal

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)

abbrev Address := BitVec 64

def arena (base : Address) (bits stride : Nat) : Region := ⟨base, 2 ^ bits * stride⟩

def offset {bits stride : Nat} (i : Index bits) (byte : Fin stride) : Nat :=
  i.val * stride + byte.val

def address {bits stride : Nat} (base : Address) (i : Index bits) (byte : Fin stride) : Address :=
  base + BitVec.ofNat 64 (offset i byte)

theorem offset_lt {bits stride : Nat} (i : Index bits) (j : Fin stride) :
    offset i j < 2 ^ bits * stride := by
  have next : i.val + 1 ≤ 2 ^ bits := i.isLt
  have room := Nat.mul_le_mul_right stride next
  rw [Nat.add_mul, Nat.one_mul] at room
  have fits := j.isLt
  unfold offset
  omega

theorem address_in_arena {base : Address} {bits stride : Nat}
    (valid : (arena base bits stride).Valid) (i : Index bits) (j : Fin stride) :
    (arena base bits stride).Contains (address base i j) :=
  caller_region_contains_offset _ valid _ (offset_lt i j)

private theorem distinct_rows {stride i j row col : Nat}
    (order : i < j) (sourceFits : row < stride) :
    i * stride + row < j * stride + col := by
  have steps : i + 1 ≤ j := order
  have multiple := Nat.mul_le_mul_right stride steps
  rw [Nat.add_mul, Nat.one_mul] at multiple
  omega

theorem offset_injective {bits stride : Nat} {i j : Index bits} {a b : Fin stride}
    (same : offset i a = offset j b) : i = j ∧ a = b := by
  change i.val * stride + a.val = j.val * stride + b.val at same
  have row : i = j := by
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with before | equal | after
    · have impossible := distinct_rows (col := b.val) before a.isLt
      omega
    · exact equal
    · have impossible := distinct_rows (col := a.val) after b.isLt
      omega
  subst j
  exact ⟨rfl, Fin.ext (by omega)⟩

theorem address_injective {base : Address} {bits stride : Nat}
    (fits : 2 ^ bits * stride ≤ 2 ^ 64) {i j : Index bits} {a b : Fin stride}
    (same : address base i a = address base j b) : i = j ∧ a = b := by
  have left := (offset_lt i a).trans_le fits
  have right := (offset_lt j b).trans_le fits
  unfold address at same
  rw [BitVec.add_right_inj] at same
  have delta := congrArg BitVec.toNat same
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt right] at delta
  exact offset_injective delta

def entries {bits stride : Nat} {α : Type} (base : Address) (read : Address → α) :
    Index bits → Fin stride → α :=
  fun i byte => read (address base i byte)

theorem addressed_permutation {base : Address} {bits stride : Nat}
    {α : Type} {source result : Address → α}
    (computed : entries (bits := bits) (stride := stride) base result =
      runPrefix (entries (bits := bits) (stride := stride) base source) (2 ^ bits))
    (i : Index bits) (j : Fin stride) :
    result (address base i j) = source (address base (reversed bits i) j) := by
  rw [run_correct] at computed
  exact congrFun (congrFun computed i) j

end Crypto.KzgBitReversal
