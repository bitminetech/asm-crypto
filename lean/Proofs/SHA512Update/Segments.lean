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

theorem refillSize_exact_when_full (input : Input) (message : Array UInt8)
    (full : refillBlockCount input message = 1) :
    input.tail.toArray.size + refillSize input message = 128 := by
  unfold refillBlockCount at full
  split at full
  · exact ‹_ ∧ _›.2
  · omega

theorem refillSize_exact_when_empty (input : Input) (message : Array UInt8)
    (noFull : refillBlockCount input message = 0)
    (nonempty : input.tail.toArray.size ≠ 0) :
    refillSize input message = message.size ∧ (pending input message).size < 128 := by
  have short : input.tail.toArray.size < 128 := by
    rw [Vector.size_toArray]
    exact Nat.mod_lt _ (by decide)
  unfold refillBlockCount at noFull
  unfold refillSize pending at *
  rw [if_neg nonempty] at noFull ⊢
  simp only [Array.size_append]
  split at noFull
  · omega
  · omega

theorem payload_start (input : Input) (message : Array UInt8)
    (available : refillBlockCount input message = 1 ∨ input.tail.toArray.size = 0) :
    128 * refillBlockCount input message = input.tail.toArray.size + refillSize input message := by
  rcases available with full | empty
  · rw [full, refillSize_exact_when_full input message full]
  · simp [refillBlockCount, refillSize, empty]

theorem pending_message_byte (input : Input) (message : Array UInt8) (i : Nat)
    (fit : i < message.size) :
    (pending input message)[input.tail.toArray.size + i]! = message[i]! := by
  have atMost : input.tail.toArray.size + i < (pending input message).size := by
    unfold pending
    rw [Array.size_append]
    omega
  rw [getElem!_pos (c := pending input message) (i := input.tail.toArray.size + i) atMost,
    getElem!_pos (c := message) (i := i) fit]
  unfold pending
  rw [Array.getElem_append_right]
  · congr 1
    omega
  · omega

theorem payload_block (input : Input) (message : Array UInt8) (i : Nat)
    (fit : i < (message.size - refillSize input message) / 128) :
    blockAt (pending input message) (128 * (refillBlockCount input message + i)) =
      blockAt message (refillSize input message + 128 * i) := by
  have available : refillBlockCount input message = 1 ∨ input.tail.toArray.size = 0 := by
    by_contra both
    have unavailable := not_or.mp both
    have h : refillBlockCount input message = 0 := by
      by_cases active : input.tail.toArray.size ≠ 0 ∧ input.tail.toArray.size + refillSize input message = 128
      · exact False.elim (unavailable.1 (if_pos active))
      · exact if_neg active
    have result := refillSize_exact_when_empty input message h unavailable.2
    rw [result.1, Nat.sub_self] at fit
    omega
  have start := payload_start input message available
  unfold blockAt
  apply Vector.ext
  intro k lhs
  simp only [Vector.getElem_ofFn]
  congr 2
  apply List.map_congr_left
  intro j inRange
  have jBound := List.mem_range.mp inRange
  rw [Nat.mul_add, start]
  rw [show input.tail.toArray.size + refillSize input message + 128 * i + 8 * k + j =
    input.tail.toArray.size + (refillSize input message + 128 * i + 8 * k + j) by omega]
  exact pending_message_byte input message _ (by omega)

theorem payload_remainder (input : Input) (message : Array UInt8)
    (available : refillBlockCount input message = 1 ∨ input.tail.toArray.size = 0) :
    (pending input message).size % 128 = (message.size - refillSize input message) % 128 := by
  have width : (pending input message).size =
      128 * refillBlockCount input message + (message.size - refillSize input message) := by
    have bound := refillSize_le input message
    have start := payload_start input message available
    unfold pending
    rw [Array.size_append]
    omega
  rw [width]
  omega

theorem tail_from_payload (input : Input) (message : Array UInt8)
    (fit : input.count.toNat + message.size < 2 ^ 64)
    (available : refillBlockCount input message = 1 ∨ input.tail.toArray.size = 0)
    (i : Fin ((count input message).toNat % 128)) :
    (tail input message fit)[i.val] =
      message[refillSize input message + 128 * ((message.size - refillSize input message) / 128) + i.val]! := by
  have start := payload_start input message available
  have size := (pending_remainder input message fit).symm.trans (payload_remainder input message available)
  have indexFit := Nat.lt_of_lt_of_eq i.isLt size
  have refillFit := refillSize_le input message
  have within : refillSize input message + 128 * ((message.size - refillSize input message) / 128) + i.val < message.size := by omega
  simp only [tail, Vector.getElem_ofFn]
  have pendingAt : 128 * ((pending input message).size / 128) + i.val =
      input.tail.toArray.size + (refillSize input message + 128 * ((message.size - refillSize input message) / 128) + i.val) := by
    rw [partition, Nat.mul_add, start]
    omega
  rw [← getElem!_pos (c := pending input message), pendingAt]
  exact pending_message_byte input message _ within

theorem tail_stays_buffered (input : Input) (message : Array UInt8)
    (fit : input.count.toNat + message.size < 2 ^ 64)
    (noFull : refillBlockCount input message = 0) (nonempty : input.tail.toArray.size ≠ 0) :
    ∀ i : Fin ((count input message).toNat % 128),
      (tail input message fit)[i.val] = (pending input message)[i.val]! := by
  have incomplete := (refillSize_exact_when_empty input message noFull nonempty).2
  intro i
  simp only [tail, Vector.getElem_ofFn, Nat.div_eq_of_lt incomplete, Nat.mul_zero, Nat.zero_add]
  exact (getElem!_pos (c := pending input message) (i := i.val) _).symm

end Crypto.Reference.SHA512Update
