import Proofs.BlsFp2Add.ARMSerial
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.BlsFp2Add

open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.Baseline (Region)
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_outside)

theorem word_read_after_disjoint_writes (m : Arm64.Memory) (dst src : Region) (words : Nat → Word)
    (count : Nat) (within : 8 * count ≤ dst.bytes) (dstValid : dst.Valid)
    (srcValid : src.Valid) (disjoint : dst.Disjoint src) (off : Nat) (fits : off + 8 ≤ src.bytes) :
    (writeWords m dst.base words count).read64 (src.base + BitVec.ofNat 64 off) =
      m.read64 (src.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply writeWords_outside
  apply within.trans
  apply caller_outside_delta _ dstValid
  intro hit
  have j := i.isLt
  exact disjoint _ ⟨hit, caller_region_contains_offset _ srcValid _ (by omega)⟩

set_option maxHeartbeats 2000000 in
theorem read_words_after_disjoint_writes (m : Arm64.Memory) (dst src : Region) (words : Nat → Word)
    (count : Nat) (within : 8 * count ≤ dst.bytes) (dstValid : dst.Valid)
    (srcValid : src.Valid) (disjoint : dst.Disjoint src) (off : Nat) (fits : off + 48 ≤ src.bytes) :
    readWords (writeWords m dst.base words count) (src.base + BitVec.ofNat 64 off) =
      readWords m (src.base + BitVec.ofNat 64 off) := by
  let changed := writeWords m dst.base words count
  let start := src.base + BitVec.ofNat 64 off
  have word (delta : Nat) (bound : delta + 8 ≤ 48) :
      changed.read64 (start + BitVec.ofNat 64 delta) = m.read64 (start + BitVec.ofNat 64 delta) := by
    unfold start changed
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact word_read_after_disjoint_writes m dst src words count within dstValid srcValid disjoint _ (by omega)
  have first := word 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
  change Crypto.BlsFpNeg.Words.mk (changed.read64 start) (changed.read64 (start + 8#64))
    (changed.read64 (start + 16#64)) (changed.read64 (start + 24#64))
    (changed.read64 (start + 32#64)) (changed.read64 (start + 40#64)) =
      Crypto.BlsFpNeg.Words.mk (m.read64 start) (m.read64 (start + 8#64))
        (m.read64 (start + 16#64)) (m.read64 (start + 24#64))
        (m.read64 (start + 32#64)) (m.read64 (start + 40#64))
  rw [first, word 8 (by decide), word 16 (by decide), word 24 (by decide),
    word 32 (by decide), word 40 (by decide)]

end Crypto.BlsFp2Add
