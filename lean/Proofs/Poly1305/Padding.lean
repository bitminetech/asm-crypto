import Proofs.Poly1305.Residue

namespace Crypto.Poly1305

open EthLib.Cryptography.ChaCha20Poly1305 (pad16 macData)
open EthLib.Base (packBytes)
open EthLib.Base.ByteOrder (toLE)

def littleEndian (bytes : ByteArray) : Nat :=
  bytes.data.foldr (fun digit acc => digit.toNat + 256 * acc) 0

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

private theorem zero_digits (n : Nat) :
    (List.replicate n (0 : UInt8)).foldr (fun digit acc => digit.toNat + 256 * acc) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem littleEndian_append_zeros (bytes : ByteArray) (n : Nat) :
    littleEndian (bytes ++ zeros n) = littleEndian bytes := by
  simp only [littleEndian, ByteArray.data_append, zeros, ← Array.foldr_toList,
    Array.toList_append, List.foldr_append, Array.toList_replicate, zero_digits]

private theorem zeros_extract (n i j : Nat) :
    (zeros n).extract i j = zeros (min j n - i) := by
  apply ByteArray.ext
  apply Array.ext
  · simp [zeros, ByteArray.data_extract]
  · intro k hk hk'
    simp [zeros, ByteArray.data_extract]

private theorem pad16_width (bytes : ByteArray) :
    (pad16 bytes).size = (16 - bytes.size % 16) % 16 := by
  unfold pad16
  exact Array.size_replicate

private theorem pad16_aligned (bytes : ByteArray) : (bytes ++ pad16 bytes).size % 16 = 0 := by
  rw [ByteArray.size_append, pad16_width]
  omega

private theorem pad16_blockCount (bytes : ByteArray) :
    ((bytes ++ pad16 bytes).size + 15) / 16 = (bytes.size + 15) / 16 := by
  have align := pad16_aligned bytes
  have width : (pad16 bytes).size < 16 := by rw [pad16_width]; omega
  simp only [ByteArray.size_append] at align ⊢
  omega

theorem paddedBlocks_pad16 (bytes : ByteArray) : paddedBlocks bytes true = rfcBlocks (bytes ++ pad16 bytes) := by
  unfold paddedBlocks rfcBlocks
  rw [pad16_blockCount]
  apply List.map_congr_left
  intro i present
  have count := List.mem_range.mp present
  rw [← pad16_blockCount] at count
  have align := pad16_aligned bytes
  have full : ((bytes ++ pad16 bytes).extract (16 * i) (16 * i + 16)).size = 16 := by
    rw [ByteArray.size_extract]
    omega
  simp only [rfcBlock, full, if_true]
  have highBit : (256 : Nat) ^ 16 = 2 ^ 128 := by decide
  rw [highBit]
  congr 1
  change littleEndian (bytes.extract (16 * i) (16 * i + 16)) =
    littleEndian ((bytes ++ pad16 bytes).extract (16 * i) (16 * i + 16))
  rw [ByteArray.extract_append]
  unfold pad16
  change _ = littleEndian (_ ++ (zeros _).extract _ _)
  rw [zeros_extract, littleEndian_append_zeros]

private theorem rfcBlock_value (bytes : ByteArray) (i : Nat) :
    rfcBlock bytes i = littleEndian (bytes.extract (16 * i) (16 * i + 16)) +
      256 ^ (bytes.extract (16 * i) (16 * i + 16)).size := rfl

theorem rfcBlocks_append_aligned (a b : ByteArray) (aligned : a.size % 16 = 0) :
    rfcBlocks (a ++ b) = rfcBlocks a ++ rfcBlocks b := by
  let n := (a.size + 15) / 16
  let m := (b.size + 15) / 16
  have sizeA : a.size = 16 * n := by dsimp [n]; omega
  have count : ((a ++ b).size + 15) / 16 = n + m := by
    simp only [ByteArray.size_append]
    dsimp [m]
    omega
  unfold rfcBlocks
  change (List.range (((a ++ b).size + 15) / 16)).map (rfcBlock (a ++ b)) =
    (List.range n).map (rfcBlock a) ++ (List.range m).map (rfcBlock b)
  rw [count, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hit
    have fits := List.mem_range.mp hit
    have chunk : (a ++ b).extract (16 * i) (16 * i + 16) = a.extract (16 * i) (16 * i + 16) := by
      rw [ByteArray.extract_append]
      have empty : b.extract (16 * i - a.size) (16 * i + 16 - a.size) = ByteArray.empty := by
        apply ByteArray.extract_eq_empty_iff.mpr
        omega
      simp [empty]
    simp only [rfcBlock_value, chunk]
  · apply List.map_congr_left
    intro i _
    have start : 16 * (n + i) = a.size + 16 * i := by omega
    simp only [Function.comp_apply, rfcBlock_value, start, BitVec.add_assoc, Nat.add_assoc,
      ByteArray.extract_append_size_add]

def aeadLengthBlock (aad ciphertext : ByteArray) : ByteArray :=
  packBytes (toLE 8 aad.size) ++ packBytes (toLE 8 ciphertext.size)

theorem aead_mac_blocks (aad ciphertext : ByteArray) :
    rfcBlocks (macData aad ciphertext) = paddedBlocks aad true ++ paddedBlocks ciphertext true ++
      rfcBlocks (aeadLengthBlock aad ciphertext) := by
  have segments : macData aad ciphertext =
      (aad ++ pad16 aad) ++ ((ciphertext ++ pad16 ciphertext) ++ aeadLengthBlock aad ciphertext) := by
    simp [macData, aeadLengthBlock, ByteArray.append_assoc]
  rw [segments, rfcBlocks_append_aligned _ _ (pad16_aligned aad),
    rfcBlocks_append_aligned _ _ (pad16_aligned ciphertext), ← paddedBlocks_pad16, ← paddedBlocks_pad16,
    List.append_assoc]

end Crypto.Poly1305
