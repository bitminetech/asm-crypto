import Proofs.BlsFp2Mul.ARMStores
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)

def wordRegion (base : Word) (n : Nat) : Region := ⟨base, 8*n⟩

theorem readWords_length (m : Arm64.Memory) (base : Word) (n : Nat) :
    (readWords m base n).length = n := by simp [readWords]

theorem readWords_of_cells {m m' : Arm64.Memory} (base : Word) (n : Nat)
    (valid : (wordRegion base n).Valid) (frame : ∀ p, (wordRegion base n).Contains p → m.cells p = m'.cells p) :
    readWords m base n = readWords m' base n := by
  unfold readWords
  apply List.map_congr_left
  intro i inside
  have hi := List.mem_range.mp inside
  apply read64_eq_of_cells
  intro k
  have hk := k.isLt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact frame _ (caller_region_contains_offset _ valid _ (by change 8*i+k.val < 8*n; omega))

theorem readWords_other (m : Arm64.Memory) (src dst : Word) (n count : Nat) (words : Nat → Word)
    (validSrc : (wordRegion src n).Valid) (validDst : (wordRegion dst count).Valid)
    (apart : (wordRegion src n).Disjoint (wordRegion dst count)) :
    readWords (writeWords m dst words count) src n = readWords m src n := by
  apply readWords_of_cells _ _ validSrc
  intro p inside
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ validDst _ (fun overlap => apart _ ⟨inside, overlap⟩))

theorem readWords_written (m : Arm64.Memory) (base : Word) (n : Nat) (words : Nat → Word)
    (size : 8 * n < 2 ^ 64) :
    readWords (writeWords m base words n) base n = (List.range n).map words := by
  unfold readWords
  apply List.map_congr_left
  intro i inside
  exact writeWords_word _ _ _ _ _ (List.mem_range.mp inside) size

theorem readWords_grants_from_table {m : Arm64.Memory} {base : Word}
    (grant : ReadWords m base 6) : Crypto.BlsFpMul.ARM64.TableReads m base := by
  exact ⟨by simpa using grant 0 (by decide), grant 1 (by decide), grant 2 (by decide),
    grant 3 (by decide), grant 4 (by decide), grant 5 (by decide)⟩

theorem read_at_lane (s : Arm64.State) :
    (List.range 12).map (atLane s 0) = wideWords s 0 ∧
    (List.range 6).map (atLane s 0) = rowWords s 0 6 ∧
    (List.range 6).map (atLane s 6) = wideWords s 6 := ⟨rfl, rfl, rfl⟩

end Crypto.BlsFp2Mul.ARM64
