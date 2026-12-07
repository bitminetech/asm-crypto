import Reference.SHA512Blocks

namespace Crypto.Reference.SHA512Final

open Crypto.Reference.SHA512Block (Block State Word)
open Crypto.Reference.SHA512Digest (finalBlockCount)
open Crypto.Reference.SHA512Blocks (compressBlocks readBlocks)
open EthLib.Base.ByteOrder (toBE)

/-- The live portion of a streaming SHA-512 state before finalization.
The count is the total bytes already accepted, including this partial block. -/
structure Input where
  chain : State
  count : Word
  tail : Vector UInt8 (count.toNat % 128)

/-- FIPS 180-4 §5.1.2 applied to the live partial block and the full byte count. -/
def padding (input : Input) : Array UInt8 :=
  let size := 128 * finalBlockCount input.count.toNat
  input.tail.toArray ++ #[0x80] ++ Array.replicate (size - input.tail.toArray.size - 17) 0 ++
    (toBE 16 (8 * input.count.toNat)).toArray

def finalBlocks (input : Input) : List Block :=
  readBlocks (padding input) (finalBlockCount input.count.toNat)

def digestState (input : Input) : State :=
  compressBlocks input.chain (finalBlocks input)

/-- The caller retains the final chaining state and receives its big-endian digest. -/
def finalize (input : Input) : Nat × State × Vector UInt8 64 :=
  let final := digestState input
  (0, final, final.bytes)

theorem padding_size (input : Input) :
    (padding input).size = 128 * finalBlockCount input.count.toNat := by
  have fit := Nat.mod_lt input.count.toNat (by decide : 0 < 128)
  simp only [padding, Array.size_append, Array.size_replicate, Vector.size_toArray,
    finalBlockCount, show (#[0x80] : Array UInt8).size = 1 from rfl]
  split <;> omega

theorem padding_eq_whole (input : Input) (message : Array UInt8)
    (count : input.count.toNat = message.size)
    (tail : input.tail.toArray = SHA512Digest.remainder message) :
    padding input = SHA512Digest.paddedRemainder message := by
  unfold padding SHA512Digest.paddedRemainder
  rw [tail, count]

theorem digest_eq_whole (input : Input) (message : Array UInt8)
    (count : input.count.toNat = message.size)
    (tail : input.tail.toArray = SHA512Digest.remainder message)
    (chain : input.chain = compressBlocks SHA512Block.initial (SHA512Digest.messageBlocks message)) :
    (finalize input).2.2 = SHA512Digest.hash message := by
  have blocks : finalBlocks input = SHA512Digest.finalBlocks message := by
    simp only [finalBlocks, readBlocks, padding_eq_whole input message count tail, count,
      SHA512Digest.finalBlocks]
    simp only [Nat.mul_comm 128]
  simp only [finalize, digestState, blocks, chain, compressBlocks, SHA512Digest.hash_stages]

end Crypto.Reference.SHA512Final
