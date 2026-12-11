import Proofs.SHA512Final.EthLibFinal

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

namespace Crypto.Reference.SHA512Digest

open Crypto.Reference.SHA512Block (Block State initial compress)
open Crypto.Reference.SHA512Blocks (chain_agrees toEthLib compressBlocks)
open Crypto.Reference.SHA512Final (lengthBytes_agrees zeroCount_agrees digest_agrees)
open EthLib.Cryptography.Hash

private abbrev wholeCount (message : Array UInt8) := message.size / 128
private abbrev prefixSize (message : Array UInt8) := 128 * wholeCount message
private abbrev padded (message : Array UInt8) := Sha512.pad ⟨message⟩

private theorem padding_split (message : Array UInt8) :
    (padded message).data = message.extract 0 (prefixSize message) ++ paddedRemainder message := by
  have size : prefixSize message ≤ message.size := by
    exact Nat.mul_div_le message.size 128
  have combine : message.extract 0 (prefixSize message) ++ remainder message = message := by
    unfold remainder
    change message.extract 0 (prefixSize message) ++ message.extract (wholeCount message * 128) message.size = _
    rw [Nat.mul_comm (wholeCount message) 128, Array.extract_append_extract, Nat.zero_min, Nat.max_eq_right size, Array.extract_size]
  change (Sha512.pad ⟨message⟩).data = _
  unfold Sha512.pad Sha512Padding.pad Sha512.BLOCK_SIZE_BYTES Sha512.LENGTH_SIZE_BYTES
  simp only [ByteArray.data_append, ByteArray.data_push, ByteArray.size, Array.push_eq_append,
    lengthBytes_agrees, paddedRemainder, remainder_size]
  rw [zeroCount_agrees]
  calc
    _ = (message.extract 0 (prefixSize message) ++ remainder message) ++ _ ++ _ ++ _ := by rw [combine]
    _ = _ := by simp only [Array.append_assoc]

private theorem prefix_size (message : Array UInt8) :
    (message.extract 0 (prefixSize message)).size = prefixSize message := by
  rw [Array.size_extract, Nat.min_eq_left]
  · omega
  · exact Nat.mul_div_le message.size 128

private theorem blockAt_agrees {a b : Array UInt8} {x y : Nat}
    (same : ∀ k, k < 128 → a[x + k]! = b[y + k]!) :
    blockAt a x = blockAt b y := by
  apply Vector.ext
  intro i hi
  simp only [blockAt, Vector.getElem_ofFn]
  apply congrArg (fun xs => BitVec.ofNat 64 (EthLib.Base.ByteOrder.ofBE xs))
  apply List.map_congr_left
  intro j hj
  have hj := List.mem_range.mp hj
  rw [Nat.add_assoc, Nat.add_assoc]
  exact same _ (by omega)

private theorem prefix_block (message : Array UInt8) (i : Nat) (inside : i < wholeCount message) :
    blockAt (padded message).data (128 * i) = blockAt message (i * 128) := by
  rw [padding_split]
  apply blockAt_agrees
  intro j hj
  have within : 128 * i + j < (message.extract 0 (prefixSize message)).size := by
    rw [prefix_size]
    change 128 * i + j < 128 * wholeCount message
    omega
  rw [getElem!_pos _ _ (by simp only [Array.size_append]; omega),
    Array.getElem_append_left within, Array.getElem_extract within]
  have idx : 0 + (128 * i + j) = i * 128 + j := by omega
  have fit := Array.getElem_extract_aux within
  rw [← idx]
  exact (getElem!_pos (c := message) (i := 0 + (128 * i + j)) fit).symm

private theorem tail_block (message : Array UInt8) (i : Nat) (inside : i < finalBlockCount message.size) :
    blockAt (padded message).data (128 * (wholeCount message + i)) =
      blockAt (paddedRemainder message) (i * 128) := by
  rw [padding_split]
  apply blockAt_agrees
  intro j hj
  have within : i * 128 + j < (paddedRemainder message).size := by
    rw [padding_size]
    omega
  rw [getElem!_pos _ _ (by simp only [Array.size_append, prefix_size, prefixSize]; omega),
    Array.getElem_append_right (by simp only [prefix_size, prefixSize]; omega)]
  have idx : 128 * (wholeCount message + i) + j - (message.extract 0 (prefixSize message)).size = i * 128 + j := by
    simp only [prefix_size, prefixSize]
    omega
  rw [← idx]
  exact (getElem!_pos (c := paddedRemainder message) (i := _) (idx.symm ▸ within)).symm

private theorem padded_blocks (message : Array UInt8) :
    ((List.range ((padded message).size / 128)).map
      (fun i => blockAt (padded message).data (128 * i))) =
      messageBlocks message ++ finalBlocks message := by
  have size : (padded message).size / 128 = wholeCount message + finalBlockCount message.size := by
    change (padded message).data.size / 128 = _
    rw [padding_split, Array.size_append, prefix_size, padding_size]
    dsimp only [prefixSize]
    omega
  rw [size, List.range_eq_range', ← List.range'_append (s := 0) (step := 1), List.map_append]
  simp only [Nat.zero_add, Nat.one_mul, messageBlocks, finalBlocks, List.range_eq_range']
  apply congrArg₂ List.append
  · apply List.map_congr_left
    intro i inside
    obtain ⟨k, hk, eq⟩ := List.mem_range'.mp inside
    exact prefix_block message i (by omega)
  · rw [show List.range' (wholeCount message) (finalBlockCount message.size) =
        (List.range' 0 (finalBlockCount message.size)).map (wholeCount message + ·) by
        simpa only [Nat.add_zero] using (List.map_add_range' (a := wholeCount message) 0 (finalBlockCount message.size) 1).symm]
    rw [List.map_map]
    apply List.map_congr_left
    intro i inside
    obtain ⟨k, hk, eq⟩ := List.mem_range'.mp inside
    exact tail_block message i (by omega)

theorem upstream_hash (message : Array UInt8) :
    Sha512.hash64 ⟨message⟩ = hash message := by
  apply Vector.toArray_inj.mp
  change (Sha512.hash ⟨message⟩).data = _
  have chain := chain_agrees (padded message) ((padded message).size / 128) 0
    (by omega) initial
  simp only [Nat.mul_zero, ← List.range_eq_range'] at chain
  have result := congrArg (fun h => (Sha512.digest h).data) chain
  have words : Crypto.Reference.SHA512Blocks.fromEthLib Sha512.initial = initial := by
    decide +kernel
  have iv := congrArg toEthLib words
  rw [Crypto.Reference.SHA512Blocks.toEthLib_fromEthLib] at iv
  unfold Sha512.hash
  simp only [Sha512.BLOCK_SIZE_BYTES, iv]
  exact result.trans (by dsimp only; rw [digest_agrees, padded_blocks]; rfl)

def upstream (message : Crypto.Reference.ByteList) : Nat × Vector UInt8 64 :=
  (0, Sha512.hash64 message.bytes)

theorem upstream_agrees (message : Crypto.Reference.ByteList) :
    upstream message = sha512 message := by
  exact congrArg (fun digest => (0, digest)) (upstream_hash message.bytes.data)

end Crypto.Reference.SHA512Digest
