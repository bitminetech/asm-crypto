import Reference.SHA512Blocks

namespace Crypto.SHA512Blocks

open Crypto.Reference.SHA512Blocks (readBlocks)
open Crypto.Reference.SHA512Digest (blockAt messageBlocks)

theorem readBlocks_prefix (message prefixBytes : Array UInt8)
    (extent : prefixBytes.size = 128 * (message.size / 128))
    (bytesAgree : ∀ i : Nat, i < prefixBytes.size → prefixBytes[i]! = message[i]!) :
    readBlocks prefixBytes (message.size / 128) = messageBlocks message := by
  unfold readBlocks messageBlocks
  apply List.map_congr_left
  intro i member
  have validBlock := List.mem_range.mp member
  rw [Nat.mul_comm i 128]
  apply Vector.ext
  intro w within
  simp only [blockAt, Vector.getElem_ofFn]
  congr 2
  apply List.map_congr_left
  intro j bound
  have validByte := List.mem_range.mp bound
  apply bytesAgree
  rw [extent]
  omega

end Crypto.SHA512Blocks
