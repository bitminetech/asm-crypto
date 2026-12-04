import Proofs.HMACSHA256.ARM64Memory
import Proofs.ARM64.ImportedABI

namespace Crypto.BlsFp12Conjugate

open Crypto.Baseline (Region)
abbrev Word := BitVec 64
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)

def copiedRegion (base : Word) (count : Nat) : Region := ⟨base, 8 * count⟩

def copyWords (m : Arm64.Memory) (dst src : Word) (count : Nat) : Arm64.Memory :=
  writeWords m dst (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i))) count

theorem copied_word (m : Arm64.Memory) (dst src : Word) (n i : Nat) (hi : i < n)
    (short : 8 * n < 2 ^ 64) :
    (copyWords m dst src n).read64 (dst + BitVec.ofNat 64 (8 * i)) =
      m.read64 (src + BitVec.ofNat 64 (8 * i)) :=
  writeWords_word m dst _ n i hi short

theorem copied_outside (m : Arm64.Memory) (dst src : Word) (n : Nat) (valid : (copiedRegion dst n).Valid)
    (p : Word) (outside : ¬(copiedRegion dst n).Contains p) :
    (copyWords m dst src n).cells p = m.cells p :=
  writeWords_outside m dst _ n p (caller_outside_delta _ valid p outside)

theorem prefix_subset {base : Word} {n count : Nat} (h : n ≤ count) {p : Word}
    (inside : (copiedRegion base n).Contains p) : (copiedRegion base count).Contains p := by
  change base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 8 * n at inside
  exact ⟨inside.1, Nat.lt_of_lt_of_le inside.2 (by change _ ≤ base.toNat + 8 * count; omega)⟩

theorem prefix_valid {base : Word} {n count : Nat} (h : n ≤ count)
    (valid : (copiedRegion base count).Valid) : (copiedRegion base n).Valid := by
  change base.toNat + 8 * count ≤ 2 ^ 64 at valid
  change base.toNat + 8 * n ≤ 2 ^ 64
  omega

/-- Before the next store, the source word is available even for exact in-place
operation. Other accepted input/output layouts are disjoint. -/
theorem source_word (m : Arm64.Memory) (dst src : Word) (n i count : Nat)
    (dv : (copiedRegion dst count).Valid) (sv : (copiedRegion src count).Valid)
    (shares : dst = src ∨ (copiedRegion dst count).Disjoint (copiedRegion src count))
    (later : n ≤ i) (fit : i < count) :
    (copyWords m dst src n).read64 (src + BitVec.ofNat 64 (8 * i)) =
      m.read64 (src + BitVec.ofNat 64 (8 * i)) := by
  apply read64_eq_of_cells
  intro j
  have jFit := j.isLt
  let address := src + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val
  have offset : address = src + BitVec.ofNat 64 (8 * i + j.val) := by
    simp only [address, BitVec.ofNat_add, BitVec.add_assoc]
  have inSource : (copiedRegion src count).Contains address := by
    rw [offset]
    exact caller_region_contains_offset _ sv _ (by change 8 * i + j.val < 8 * count; omega)
  have out : ¬(copiedRegion dst n).Contains address := by
    rcases shares with same | disjoint
    · subst dst
      intro before
      have volume : src.toNat + 8 * count ≤ 2 ^ 64 := sv
      have addrValue : address.toNat = src.toNat + (8 * i + j.val) := by
        rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      change _ ∧ address.toNat < src.toNat + 8 * n at before
      omega
    · exact fun inside => disjoint address ⟨prefix_subset (by omega : n ≤ count) inside, inSource⟩
  exact copied_outside m dst src n (prefix_valid (by omega : n ≤ count) dv) address out

end Crypto.BlsFp12Conjugate
