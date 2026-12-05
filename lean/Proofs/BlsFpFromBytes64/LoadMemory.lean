import Proofs.BlsFpFromBytes64.Encoding
import Proofs.HMACSHA256.RegionSlice
import Proofs.HMACSHA256.ARM64Memory
import Proofs.BlsFpNeg.ARM64Serial

namespace Crypto.BlsFpFromBytes64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)

def limbWord (m : Arm64.Memory) (p : Word) (i : Nat) : Word :=
  if i < 8 then decodeWord m (p + BitVec.ofNat 64 (56 - 8 * i)) else 0#64

def encodedLocals (m : Arm64.Memory) (source target : Word) (count : Nat) : Arm64.Memory :=
  writeWords m target (limbWord m source) count

theorem encoded_reads_source (m : Arm64.Memory) (source target : Word)
    (extent : (⟨source, 64⟩ : Region).Valid) (targetExtent : (⟨target, 96⟩ : Region).Valid)
    (separate : (⟨target, 96⟩ : Region).Disjoint ⟨source, 64⟩)
    (count offset : Nat) (countOK : count ≤ 12) (offsetOK : offset + 8 ≤ 64) :
    decodeWord (encodedLocals m source target count) (source + BitVec.ofNat 64 offset) =
      decodeWord m (source + BitVec.ofNat 64 offset) := by
  rw [← reverse_load_word, ← reverse_load_word]
  congr 1
  apply read64_eq_of_cells
  intro i
  let bytes : Region := ⟨target, 96⟩
  let written := regionSlice bytes 0 (8 * count)
  have within : 0 + 8 * count ≤ bytes.bytes := by change _ ≤ 96; omega
  have valid := regionSlice_valid _ _ _ targetExtent within
  have before : (⟨source, 64⟩ : Region).Contains
      (source + BitVec.ofNat 64 offset + BitVec.ofNat 64 i.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ extent _ (by have := i.isLt; change _ < 64; omega)
  have delta := caller_outside_delta written valid _
    (fun h => separate _ ⟨regionSlice_inside _ _ _ targetExtent within _ h, before⟩)
  have start : written.base = target := by simp [written, regionSlice, bytes]
  rw [start] at delta
  exact writeWords_outside _ _ _ _ _ delta

set_option maxHeartbeats 1800000 in
theorem encoded_low (m : Arm64.Memory) (source target : Word) :
    readWords (encodedLocals m source target 12) target = lowWords m source := by
  have word (i : Nat) (index : i < 12) :
      (encodedLocals m source target 12).read64 (target + BitVec.ofNat 64 (8 * i)) =
        limbWord m source i := writeWords_word m target _ 12 i index (by decide)
  have w0 := word 0 (by decide)
  have w1 := word 1 (by decide)
  have w2 := word 2 (by decide)
  have w3 := word 3 (by decide)
  have w4 := word 4 (by decide)
  have w5 := word 5 (by decide)
  simp only [Nat.reduceMul, BitVec.add_zero] at w0 w1 w2 w3 w4 w5
  change Crypto.BlsFpNeg.Words.mk ((encodedLocals m source target 12).read64 target)
    ((encodedLocals m source target 12).read64 (target + 8#64))
    ((encodedLocals m source target 12).read64 (target + 16#64))
    ((encodedLocals m source target 12).read64 (target + 24#64))
    ((encodedLocals m source target 12).read64 (target + 32#64))
    ((encodedLocals m source target 12).read64 (target + 40#64)) = _
  rw [w0, w1, w2, w3, w4, w5]
  rfl

theorem encoded_high (m : Arm64.Memory) (source target : Word) :
    readWords (encodedLocals m source target 12) (target + 48#64) = highWords m source := by
  have word (i : Nat) (index : i < 12) :
      (encodedLocals m source target 12).read64 (target + BitVec.ofNat 64 (8 * i)) =
        limbWord m source i := writeWords_word m target _ 12 i index (by decide)
  have w6 := word 6 (by decide)
  have w7 := word 7 (by decide)
  have w8 := word 8 (by decide)
  have w9 := word 9 (by decide)
  have w10 := word 10 (by decide)
  have w11 := word 11 (by decide)
  simp only [Nat.reduceMul] at w6 w7 w8 w9 w10 w11
  simp only [readWords, BitVec.add_assoc, BitVec.reduceAdd]
  rw [w6, w7, w8, w9, w10, w11]
  simp (config := {decide := true}) [limbWord, highWords]

theorem inputs_agree {m n : Arm64.Memory} {p : Word}
    (read : ∀ i < 64, m.read8 (p + BitVec.ofNat 64 i) = n.read8 (p + BitVec.ofNat 64 i)) :
    inputAt m p = inputAt n p := by
  unfold inputAt octets
  congr 2
  apply List.map_congr_left
  intro i member
  rw [read i (List.mem_range.mp member)]

end Crypto.BlsFpFromBytes64
