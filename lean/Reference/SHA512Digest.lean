import Reference.SHA512Block
import Reference.SHA256

namespace Crypto.Reference.SHA512Digest

open Crypto.Reference.SHA512Block (Block State compress initial)
open EthLib.Base.ByteOrder (ofBE toBE)

/-- Read one 128-byte block as sixteen big-endian SHA-512 words. -/
def blockAt (bytes : Array UInt8) (base : Nat) : Block :=
  Vector.ofFn fun i =>
    BitVec.ofNat 64 (ofBE ((List.range 8).map (fun j => bytes[base + 8 * i.val + j]!)))

def messageBlocks (message : Array UInt8) : List Block :=
  (List.range (message.size / 128)).map (fun index => blockAt message (index * 128))

def remainder (message : Array UInt8) : Array UInt8 :=
  message.extract (message.size / 128 * 128) message.size

/-- Number of blocks needed for both the remaining octets and the 128-bit length. -/
def finalBlockCount (size : Nat) : Nat :=
  if size % 128 < 112 then 1 else 2

/-- FIPS 180-4 section 5.1.2. Encode the full bit count in sixteen bytes. -/
def paddedRemainder (message : Array UInt8) : Array UInt8 :=
  let tail := remainder message
  let space := 128 * finalBlockCount message.size
  tail ++ #[0x80] ++ Array.replicate (space - tail.size - 17) 0 ++
    (toBE 16 (8 * message.size)).toArray

def finalBlocks (message : Array UInt8) : List Block :=
  let padded := paddedRemainder message
  (List.range (finalBlockCount message.size)).map (fun index => blockAt padded (index * 128))

/-- SHA-512 for a byte string under the FIPS padding, compression, and output rules. -/
def hash (message : Array UInt8) : Vector UInt8 64 :=
  ((messageBlocks message ++ finalBlocks message).foldl (fun state block => compress block state) initial).bytes

theorem hash_stages (message : Array UInt8) :
    hash message =
      ((finalBlocks message).foldl (fun state block => compress block state)
        ((messageBlocks message).foldl (fun state block => compress block state) initial)).bytes := by
  rw [hash, List.foldl_append]

theorem remainder_size (message : Array UInt8) : (remainder message).size = message.size % 128 := by
  simp only [remainder, Array.size_extract, Nat.min_self]
  have starts := Nat.mod_add_div message.size 128
  omega

theorem finalBlockCount_bounds (size : Nat) : 1 ≤ finalBlockCount size ∧ finalBlockCount size ≤ 2 := by
  unfold finalBlockCount
  split <;> decide


theorem padding_size (message : Array UInt8) :
    (paddedRemainder message).size = 128 * finalBlockCount message.size := by
  have tail := remainder_size message
  have fit := Nat.mod_lt message.size (by decide : 0 < 128)
  unfold paddedRemainder
  simp only [Array.size_append, Array.size_replicate, Vector.size_toArray, tail, finalBlockCount,
    show (#[0x80] : Array UInt8).size = 1 by rfl]
  split <;> omega

theorem messageBlocks_length (message : Array UInt8) :
    (messageBlocks message).length = message.size / 128 := by
  simp [messageBlocks]

theorem finalBlocks_length (message : Array UInt8) :
    (finalBlocks message).length = finalBlockCount message.size := by
  simp [finalBlocks]


/-- One-shot SHA-512 uses the shared ByteList encoding and always returns success. -/
def sha512 (message : Crypto.Reference.ByteList) : Nat × Vector UInt8 64 :=
  (0, hash message.bytes.data)

theorem byteList_length_fit (message : Crypto.Reference.ByteList)
    (layout : message.WellFormed) (size : message.size < 2 ^ 64) :
    message.bytes.size < 2 ^ 64 := by
  obtain ⟨_, _, start, used⟩ := layout
  omega


theorem stateWords_injective {left right : State} (same : left.words = right.words) :
    left = right := by
  cases left
  cases right
  simpa [State.words] using same


theorem tailCount (count : BitVec 64) : (count &&& 127#64).toNat = count.toNat % 128 := by
  rw [BitVec.toNat_and, show (127#64 : BitVec 64).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- The native split into two words retains all 67 possible bit-count bits. -/
theorem lengthWords_correct (bytes : BitVec 64) :
    (bytes >>> 61).toNat * 2 ^ 64 + (bytes <<< 3).toNat = 8 * bytes.toNat := by
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

end Crypto.Reference.SHA512Digest
