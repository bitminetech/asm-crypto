import Proofs.HMACSHA256.EncodedByteList
import Proofs.HMACSHA256.ARM64Memory
import Proofs.Borrow

namespace Crypto.Ed25519.Hash

open Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)

def prefixDescriptor (bytes : ByteArray) : ByteList := ⟨88, 24, bytes⟩

theorem prefixDescriptor_layout (bytes : ByteArray) (length : bytes.size = 32 ∨ bytes.size = 64) :
    (prefixDescriptor bytes).WellFormed := by
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 88 ∧ bytes.size ≤ 88 - 24
  refine ⟨by decide, by decide, by decide, ?_⟩
  change bytes.size ≤ 64
  omega

theorem copy_preserves_input_word (m : Arm64.Memory) (source dest : BitVec 64) (word : Nat → BitVec 64)
    (words n : Nat) (fit : n < words)
    (sourceValid : (⟨source, 8 * words⟩ : Region).Valid)
    (destValid : (⟨dest, 8 * words⟩ : Region).Valid)
    (apart : (⟨dest, 8 * words⟩ : Region).Disjoint ⟨source, 8 * words⟩) :
    (writeWords m dest word n).read64 (source + BitVec.ofNat 64 (8 * n)) =
      m.read64 (source + BitVec.ofNat 64 (8 * n)) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  let p := source + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 j.val
  have inside : (⟨source, 8 * words⟩ : Region).Contains p := by
    unfold p
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ sourceValid _ (by
      change 8 * n + j.val < 8 * words
      have := j.isLt
      omega)
  have away := caller_outside_delta _ destValid p (fun hit => apart p ⟨hit, inside⟩)
  exact (Nat.mul_le_mul_left 8 (Nat.le_of_lt fit)).trans away

theorem remaining_bytes {words n : Nat} (fit : n < words) :
    BitVec.ofNat 64 (8 * (words - n)) - 8#64 = BitVec.ofNat 64 (8 * (words - (n + 1))) := by
  rw [show 8 * (words - n) = 8 * (words - (n + 1)) + 8 by omega, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem last_word {words n : Nat} (fit : n < words) (width : 8 * words < 2^64) :
    BitVec.ofNat 64 (8 * (words - n)) = 8#64 ↔ n + 1 = words := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change 8 * (words - n) = 8 ↔ _
  omega

theorem next_word (n : Nat) :
    BitVec.ofNat 64 (8 * n) + 8#64 = BitVec.ofNat 64 (8 * (n + 1)) := by
  rw [Nat.mul_succ, BitVec.ofNat_add]

end Crypto.Ed25519.Hash
