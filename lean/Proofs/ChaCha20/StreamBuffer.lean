import Proofs.ChaCha20.XorMemory
import Proofs.ChaCha20.Stream

namespace Crypto.ChaCha20

open EthLib.Base (byteAtOrZero)

def buffer (m : Arm64.Memory) (p : Address) (n : Nat) : ByteArray := ⟨(readBytes m p n).toArray⟩

@[simp] theorem buffer_size (m : Arm64.Memory) (p : Address) (n : Nat) : (buffer m p n).size = n := by
  simp [buffer, ByteArray.size]

private theorem buffer_byte (m : Arm64.Memory) (p : Address) (n i : Nat) (inside : i < n) :
    byteAtOrZero (buffer m p n) i = UInt8.ofBitVec (m.read8 (atByte p i)) := by
  have fit : i < (buffer m p n).size := by simpa using inside
  simp only [byteAtOrZero, dif_pos fit]
  change (readBytes m p n)[i] = _
  simp only [readBytes, Vector.getElem_ofFn, atByte]

theorem buffer_reference (initial out : Arm64.Memory) (key nonce source target : Address) (counter : UInt32)
    (n : Nat) (limit : counter.toNat + (n + 63) / 64 ≤ 2 ^ 32)
    (bytes : ∀ i, i < n → out.read8 (atByte target i) = initial.read8 (atByte source i) ^^^
      ((Crypto.Reference.chacha20Block (readBytes initial key 32) (counter + UInt32.ofNat (i / 64))
        (readBytes initial nonce 12))[i % 64]'(by omega)).toBitVec) :
    Crypto.Reference.chacha20Xor (readBytes initial key 32) counter (readBytes initial nonce 12)
      (buffer initial source n) = .ok (buffer out target n) := by
  apply xor_from_chunks
  · simpa only [buffer_size] using limit
  · simp only [buffer_size]
  · intro block byte within slice
    rw [buffer_size] at slice
    rw [buffer_byte _ _ _ _ slice, buffer_byte _ _ _ _ slice]
    apply UInt8.toBitVec_inj.mp
    simp only [UInt8.toBitVec_ofBitVec, UInt8.toBitVec_xor]
    have indexes := offset_in_block block byte within
    simpa only [indexes.1, indexes.2] using bytes (64 * block + byte) slice

end Crypto.ChaCha20
