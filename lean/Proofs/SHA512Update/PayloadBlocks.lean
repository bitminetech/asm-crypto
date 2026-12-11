import Proofs.SHA512Update.Segments
import Proofs.SHA512Update.EthLibUpdate

namespace Crypto.Reference.SHA512Update

open Crypto.Reference.SHA512Block (Block State Word)
open Crypto.Reference.SHA512Digest (blockAt)
open Crypto.Reference.SHA512Blocks (compressBlocks readBlocks)
open Crypto.Reference.SHA512Final (Input)

def segmentBytes (bytes : Array UInt8) (start length : Nat) : Vector UInt8 length :=
  Vector.ofFn fun i => bytes[start + i.val]!

theorem blockAt_segment (bytes : Array UInt8) (start length j : Nat) (bounds : j + 128 ≤ length) :
    blockAt (segmentBytes bytes start length).toArray j = blockAt bytes (start + j) := by
  unfold blockAt
  apply Vector.ext
  intro k hk
  simp only [Vector.getElem_ofFn]
  congr 2
  apply List.map_congr_left
  intro i hi
  have small := List.mem_range.mp hi
  have within : j + 8 * k + i < length := by omega
  rw [getElem!_pos (segmentBytes bytes start length).toArray _ (by simpa using within)]
  simp only [segmentBytes, Vector.toArray_ofFn, Array.getElem_ofFn]
  congr 1
  omega

theorem readBlocks_segmentBytes (bytes : Array UInt8) (start count : Nat) :
    readBlocks (segmentBytes bytes start (128 * count)).toArray count =
      (List.range count).map (fun i => blockAt bytes (start + 128 * i)) := by
  unfold readBlocks
  apply List.map_congr_left
  intro i hi
  exact blockAt_segment bytes start (128 * count) (128 * i) (by have := List.mem_range.mp hi; omega)

theorem payload_blocks (input : Input) (message : Array UInt8) :
    let start := refillSize input message
    let n := (message.size - start) / 128
    blocksFrom (pending input message) (refillBlockCount input message) n =
      readBlocks (segmentBytes message start (128 * n)).toArray n := by
  dsimp only
  rw [readBlocks_segmentBytes]
  unfold blocksFrom
  rw [List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro i hi
  exact payload_block input message i (List.mem_range.mp hi)

theorem seeded_chain_from_segments (input : Input) (message : Array UInt8) :
    let first := refillBlockCount input message
    let start := refillSize input message
    let n := (message.size - start) / 128
    ethLibChain input message =
      compressBlocks
        (compressBlocks input.chain (readBlocks (pending input message) first))
        (readBlocks (segmentBytes message start (128 * n)).toArray n) := by
  rw [seeded_chain_agrees]
  exact (chain_segment input message).trans
    (congrArg (compressBlocks (compressBlocks input.chain (readBlocks (pending input message)
      (refillBlockCount input message)))) (payload_blocks input message))

attribute [local irreducible] blockAt segmentBytes

set_option maxRecDepth 8192 in
theorem payload_blocks_by_copy (bytes : Array UInt8) (start count : Nat) :
    ((List.range count).flatMap fun i => readBlocks (segmentBytes bytes (start + 128 * i) 128).toArray 1) =
      readBlocks (segmentBytes bytes start (128 * count)).toArray count := by
  rw [readBlocks_segmentBytes]
  induction count with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, ih, List.flatMap_singleton,
      List.map_singleton]
    congr 1
    change [blockAt (segmentBytes bytes (start + 128 * i) 128).toArray 0] = [_]
    exact congrArg (fun b => [b]) (by
      simpa only [Nat.add_zero] using blockAt_segment bytes (start + 128 * i) 128 0 (by decide))

end Crypto.Reference.SHA512Update
