import Reference.SHA512Digest

namespace Crypto.Reference.SHA512Blocks

open Crypto.Reference.SHA512Block (Block State Word compress)
open Crypto.Reference.SHA512Digest (blockAt)
open EthLib.Base.ByteOrder (ofLE toLE)

/-- FIPS 180-4 §6.4.2 applies the compression function in order,
starting from the supplied chaining state. The caller supplies complete
blocks, so there is no padding or initialization at this entry. -/
def compressBlocks (state : State) (blocks : List Block) : State :=
  blocks.foldl (fun hash block => compress block hash) state

/-- Decode the complete blocks with the same big-endian word codec as
the SHA-512 digest reference. Invocation layouts establish the byte extent. -/
def readBlocks (data : Array UInt8) (count : Nat) : List Block :=
  (List.range count).map fun i => blockAt data (128 * i)

theorem readBlocks_length (data : Array UInt8) (count : Nat) :
    (readBlocks data count).length = count := by
  simp [readBlocks]

theorem readBlocks_eq_messageBlocks (data : Array UInt8) (count : Nat)
    (extent : data.size = 128 * count) :
    readBlocks data count = Crypto.Reference.SHA512Digest.messageBlocks data := by
  have size : data.size / 128 = count := by
    rw [extent, Nat.mul_comm]
    exact Nat.mul_div_cancel _ (by decide)
  simp only [readBlocks, Crypto.Reference.SHA512Digest.messageBlocks, size, Nat.mul_comm 128]

def readState (bytes : Vector UInt8 64) : State :=
  let word (i : Nat) : Word :=
    BitVec.ofNat 64 (ofLE (Vector.ofFn fun j : Fin 8 => bytes[8 * i + j.val]!))
  ⟨word 0, word 1, word 2, word 3, word 4, word 5, word 6, word 7⟩

def writeState (state : State) : Vector UInt8 64 :=
  Vector.ofFn fun i =>
    (toLE 8 state.words[i.val / 8]!.toNat)[i.val % 8]!

def sha512Blocks (state : State) (data : Array UInt8) (count : Nat) : Nat × State :=
  (0, compressBlocks state (readBlocks data count))

end Crypto.Reference.SHA512Blocks
