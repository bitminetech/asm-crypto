import Proofs.SHA512Final.ReferencePadding
import Proofs.SHA512Blocks.EthLibCompression
import EthLib.Base.Proofs.ByteOrder
import Mathlib.Tactic.IntervalCases

namespace Crypto.Reference.SHA512Final

open Crypto.Reference.SHA512Digest (finalBlockCount)
open Crypto.Reference.SHA512Blocks (toEthLib)
open EthLib.Base.ByteOrder (toBE getElem_toBE)
open EthLib.Cryptography.Hash

private theorem power_bytes (n : Nat) : 256 ^ n = 2 ^ (8 * n) := by
  exact (Nat.pow_mul 2 8 n).symm

theorem lengthBytes_agrees (count : Nat) :
    (Sha512.lengthBytes count).data = (toBE 16 (8 * count)).toArray := by
  apply Array.ext
  · simp [Sha512.lengthBytes, Sha512.LENGTH_SIZE_BYTES]
  intro i left right
  have fit : i < 16 := by simpa [Sha512.lengthBytes, Sha512.LENGTH_SIZE_BYTES] using left
  simp only [Sha512.lengthBytes, Array.getElem_ofFn, Vector.getElem_toArray, getElem_toBE,
    power_bytes, Nat.shiftRight_eq_div_pow, UInt8.ofNat_mod_size]
  rw [show 120 - 8 * i = 8 * (16 - 1 - i) by omega, Nat.mul_comm count 8]
  apply UInt8.toNat.inj
  simp

theorem zeroCount_agrees (count : Nat) :
    128 * finalBlockCount count - count % 128 - 17 =
      Sha512Padding.paddingZeros 128 16 count := by
  unfold finalBlockCount Sha512Padding.paddingZeros
  split <;> omega

/-- The final call consumes the suffix of the actual FIPS padding following the
already compressed whole blocks, whose bytes are arbitrary. -/
theorem upstream_padding (input : Input) (processed : Array UInt8)
    (size : processed.size = input.count.toNat / 128 * 128) :
    (Sha512.pad ⟨processed ++ input.tail.toArray⟩).data = processed ++ padding input := by
  have full : (processed ++ input.tail.toArray).size = input.count.toNat := by
    simp only [Array.size_append, size, Vector.size_toArray]
    have := Nat.mod_add_div input.count.toNat 128
    omega
  unfold Sha512.pad Sha512Padding.pad Sha512.BLOCK_SIZE_BYTES Sha512.LENGTH_SIZE_BYTES
  simp only [ByteArray.data_append, ByteArray.push, ByteArray.size]
  rw [full, lengthBytes_agrees]
  unfold padding
  rw [Array.push_eq_append]
  simp only [Vector.size_toArray, zeroCount_agrees, Array.append_assoc]

def seededChain (input : Input) : Sha512.State :=
  Sha512.chain ⟨padding input⟩ (finalBlockCount input.count.toNat) 0
    (by simp [Sha512.BLOCK_SIZE_BYTES, ByteArray.size, padding_size]) (toEthLib input.chain)

theorem seededChain_agrees (input : Input) :
    seededChain input = toEthLib (digestState input) := by
  unfold seededChain
  have chain := Crypto.Reference.SHA512Blocks.chain_agrees ⟨padding input⟩
      (finalBlockCount input.count.toNat) 0 (by simp [ByteArray.size, padding_size]) input.chain
  simp only [Nat.mul_zero, ← List.range_eq_range'] at chain
  exact chain

private theorem octet (w : BitVec 64) (j : Nat) (fit : j < 8) :
    ((UInt64.ofBitVec w) >>> UInt64.ofNat (8 * (7 - j))).toUInt8 =
      (toBE 8 w.toNat)[j] := by
  apply UInt8.toNat.inj
  have small : 8 * (7 - j) < 64 := by omega
  rw [getElem_toBE fit]
  simp [Nat.mod_eq_of_lt small, show 8 - 1 = 7 by decide, power_bytes,
    Nat.shiftRight_eq_div_pow]

private theorem pushWord_agrees (out : ByteArray) (w : BitVec 64) :
    (Sha512.pushWord out (UInt64.ofBitVec w)).data = out.data ++ (toBE 8 w.toNat).toArray := by
  have octets : [
      ((UInt64.ofBitVec w) >>> 56).toUInt8, ((UInt64.ofBitVec w) >>> 48).toUInt8,
      ((UInt64.ofBitVec w) >>> 40).toUInt8, ((UInt64.ofBitVec w) >>> 32).toUInt8,
      ((UInt64.ofBitVec w) >>> 24).toUInt8, ((UInt64.ofBitVec w) >>> 16).toUInt8,
      ((UInt64.ofBitVec w) >>> 8).toUInt8, (UInt64.ofBitVec w).toUInt8] =
        (toBE 8 w.toNat).toList := by
    apply List.ext_get
    · simp
    intro j a b
    have fit : j < 8 := by simpa using b
    simp only [List.get_eq_getElem, Vector.getElem_toList]
    interval_cases j
    · exact octet w 0 (by decide)
    · exact octet w 1 (by decide)
    · exact octet w 2 (by decide)
    · exact octet w 3 (by decide)
    · exact octet w 4 (by decide)
    · exact octet w 5 (by decide)
    · exact octet w 6 (by decide)
    · exact (show (UInt64.ofBitVec w).toUInt8 = ((UInt64.ofBitVec w) >>> 0).toUInt8 by simp).trans
        (octet w 7 (by decide))
  apply Array.toList_inj.mp
  simpa only [Sha512.pushWord, ByteArray.push, Array.toList_push, Array.toList_append,
    Vector.toList_toArray, List.append_assoc, List.singleton_append, List.nil_append]
    using congrArg (out.data.toList ++ ·) octets

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 16384 in
theorem digest_agrees (s : Crypto.Reference.SHA512Block.State) :
    (Sha512.digest (toEthLib s)).data = s.bytes.toArray := by
  simp only [Sha512.digest, toEthLib, pushWord_agrees, ByteArray.emptyWithCapacity,
    Array.empty_append]
  apply Array.ext
  · rfl
  intro i a b
  have fit : i < 64 := by simpa using b
  simp only [Vector.getElem_toArray, Crypto.Reference.SHA512Block.State.bytes, Vector.getElem_ofFn]
  interval_cases i <;>
    simp (config := {decide := true}) only [Array.getElem_append_left, Array.getElem_append_right,
      Array.size_append, Vector.size_toArray, Vector.getElem_toArray, getElem!_pos,
      Crypto.Reference.SHA512Block.State.words, Vector.getElem_ofFn] <;> rfl

theorem seededDigest_agrees (input : Input) :
    (Sha512.digest (seededChain input)).data = (finalize input).2.2.toArray := by
  rw [seededChain_agrees, digest_agrees]
  rfl

end Crypto.Reference.SHA512Final
