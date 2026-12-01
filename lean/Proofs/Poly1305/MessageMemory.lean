import Proofs.Poly1305.Accumulate
import Proofs.Poly1305.Key

namespace Crypto.Poly1305

open Crypto.ChaCha20 (readBytes)

def messageAt (m : Arm64.Memory) (p : Word) (n : Nat) : ByteArray := ⟨(readBytes m p n).toArray⟩

@[simp] theorem messageAt_size (m : Arm64.Memory) (p : Word) (n : Nat) : (messageAt m p n).size = n :=
  (readBytes m p n).size_toArray

@[simp] theorem messageAt_get (m : Arm64.Memory) (p : Word) (n i : Nat) (hi : i < (messageAt m p n).size) :
    (messageAt m p n)[i] = UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i)) := by
  have inside : i < n := by simpa using hi
  change (readBytes m p n).toArray[i] = _
  simp [readBytes, inside]

theorem messageAt_congr {m m' : Arm64.Memory} {p : Word} {n : Nat}
    (same : ∀ i < n, m.read8 (p + BitVec.ofNat 64 i) = m'.read8 (p + BitVec.ofNat 64 i)) :
    messageAt m p n = messageAt m' p n := by
  apply ByteArray.ext
  apply Array.ext
  · simp [messageAt]
  · intro i hi hi'
    change (messageAt m p n)[i]'hi = (messageAt m' p n)[i]'hi'
    rw [messageAt_get, messageAt_get, same i (by simpa using hi)]

theorem messageAt_extract (m : Arm64.Memory) (p : Word) (n start stop : Nat) :
    (messageAt m p n).extract start stop = messageAt m (p + BitVec.ofNat 64 start) (min stop n - start) := by
  apply ByteArray.ext
  apply Array.ext
  · change ((messageAt m p n).extract start stop).size =
      (messageAt m (p + BitVec.ofNat 64 start) (min stop n - start)).size
    rw [ByteArray.size_extract, messageAt_size, messageAt_size]
  · intro i hi hi'
    change ((messageAt m p n).extract start stop)[i]'hi =
      (messageAt m (p + BitVec.ofNat 64 start) (min stop n - start))[i]'hi'
    rw [ByteArray.getElem_extract, messageAt_get, messageAt_get, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem packed_full (m : Arm64.Memory) (p : Word) :
    littleEndian (messageAt m p 16) = packWords (m.read64 p) (m.read64 (p + 8#64)) :=
  read128_words m p

theorem packed_tail {m m' : Arm64.Memory} {p buffer : Word} {n : Nat} (short : n ≤ 16)
    (copied : ∀ i < 16, m'.read8 (buffer + BitVec.ofNat 64 i) =
      if i < n then m.read8 (p + BitVec.ofNat 64 i) else 0#8) :
    packWords (m'.read64 buffer) (m'.read64 (buffer + 8#64)) = littleEndian (messageAt m p n) := by
  rw [← packed_full]
  have image : messageAt m' buffer 16 = messageAt m p n ++ zeros (16 - n) := by
    apply ByteArray.ext
    apply Array.ext
    · change (messageAt m' buffer 16).size = (messageAt m p n ++ zeros (16 - n)).size
      rw [ByteArray.size_append, messageAt_size, messageAt_size]
      change 16 = n + (Array.replicate (16 - n) (0 : UInt8)).size
      rw [Array.size_replicate]
      omega
    · intro i hi hi'
      change (messageAt m' buffer 16)[i]'hi = (messageAt m p n ++ zeros (16 - n))[i]'hi'
      have inside : i < 16 := by simpa using hi
      rw [messageAt_get, copied i inside]
      by_cases data : i < n
      · rw [if_pos data, ByteArray.getElem_append_left (by simpa using data), messageAt_get]
      · rw [if_neg data, ByteArray.getElem_append_right (by simpa using Nat.le_of_not_lt data)]
        simp [zeros]
  rw [image, littleEndian_append_zeros]

attribute [local irreducible] messageAt

set_option maxHeartbeats 1900000 in
theorem messageChunks_head (m : Arm64.Memory) (p : Word) (n : Nat) (nonzero : n ≠ 0) :
    messageChunks (messageAt m p n) = littleEndian (messageAt m p (min n 16)) ::
      messageChunks (messageAt m (p + 16#64) (n - 16)) := by
  have count : (n + 15) / 16 = (n - 16 + 15) / 16 + 1 := by omega
  unfold messageChunks
  simp only [messageAt_size]
  conv_lhs => rw [count, List.range_succ_eq_map, List.map_cons, List.map_map]
  apply congrArg₂ List.cons
  · change littleEndian ((messageAt m p n).extract 0 16) = littleEndian (messageAt m p (min n 16))
    rw [messageAt_extract, Nat.sub_zero, Nat.min_comm, BitVec.add_zero]
  · apply List.map_congr_left
    intro i _
    change littleEndian ((messageAt m p n).extract (16 * (i + 1)) (16 * (i + 1) + 16)) =
      littleEndian ((messageAt m (p + 16#64) (n - 16)).extract (16 * i) (16 * i + 16))
    have early : 16 * (i + 1) = 16 + 16 * i := by omega
    simp only [messageAt_extract, early]
    have start : (p + 16#64) + BitVec.ofNat 64 (16 * i) = p + BitVec.ofNat 64 (16 + 16 * i) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    have length : min (16 + 16 * i + 16) n - (16 + 16 * i) =
        min (16 * i + 16) (n - 16) - 16 * i := by omega
    rw [start, length]

end Crypto.Poly1305
