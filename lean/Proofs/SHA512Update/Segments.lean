import Reference.SHA512Update

namespace Crypto.Reference.SHA512Update

open Crypto.Reference.SHA512Block (Block Word)
open Crypto.Reference.SHA512Digest (blockAt)
open Crypto.Reference.SHA512Blocks (compressBlocks readBlocks)
open Crypto.Reference.SHA512Final (Input)

def refillSize (input : Input) (message : Array UInt8) : Nat :=
  if input.tail.toArray.size = 0 then 0
  else min (128 - input.tail.toArray.size) message.size

def refillBlockCount (input : Input) (message : Array UInt8) : Nat :=
  if input.tail.toArray.size ≠ 0 ∧
      input.tail.toArray.size + refillSize input message = 128 then 1 else 0

theorem refillSize_le (input : Input) (message : Array UInt8) :
    refillSize input message ≤ message.size := by
  simp [refillSize]
  split <;> omega

theorem partition (input : Input) (message : Array UInt8) :
    (pending input message).size / 128 =
      refillBlockCount input message + (message.size - refillSize input message) / 128 := by
  have live := Nat.mod_lt input.count.toNat (by decide : 0 < 128)
  unfold refillBlockCount refillSize pending
  simp only [Vector.size_toArray, Array.size_append]
  split <;> split <;> omega

theorem initial_payload_aligned {ptr offset : Nat} (ptrAlign : ptr % 8 = 0)
    (offsetAlign : offset % 8 = 0) : (ptr + offset) % 8 = 0 := by omega

theorem refill_payload_alignment {ptr copied blocks : Nat} (ptrAlign : ptr % 8 = 0) :
    (ptr + copied + 128 * blocks) % 8 = copied % 8 := by omega

def blocksFrom (bytes : Array UInt8) (start count : Nat) : List Block :=
  (List.range' start count).map fun i => blockAt bytes (128 * i)

theorem readBlocks_segment {bytes : Array UInt8} (first rest : Nat) :
    readBlocks bytes (first + rest) = readBlocks bytes first ++ blocksFrom bytes first rest := by
  unfold readBlocks blocksFrom
  rw [List.range_eq_range', List.range_eq_range', ← List.range'_append_1, List.map_append]
  simp

theorem chain_segment (input : Input) (message : Array UInt8) :
    let bytes := pending input message
    let first := refillBlockCount input message
    let rest := (message.size - refillSize input message) / 128
    chain input message =
      compressBlocks (compressBlocks input.chain (readBlocks bytes first)) (blocksFrom bytes first rest) := by
  dsimp only
  rw [chain, partition, readBlocks_segment, compressBlocks, List.foldl_append]
  rfl

end Crypto.Reference.SHA512Update
