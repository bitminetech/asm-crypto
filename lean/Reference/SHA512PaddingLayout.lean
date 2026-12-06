import Reference.SHA512Digest

namespace Crypto.Reference.SHA512Digest

open EthLib.Base.ByteOrder (toBE)
open Crypto.Reference.SHA512Block (Block State compress)

def lengthOffset (message : Array UInt8) : Nat := 128 * finalBlockCount message.size - 16

private def markedTail (message : Array UInt8) : Array UInt8 := remainder message ++ #[0x80]

private def paddedTail (message : Array UInt8) : Array UInt8 :=
  markedTail message ++ Array.replicate (128 * finalBlockCount message.size - (remainder message).size - 17) 0

private theorem join (message : Array UInt8) :
    paddedRemainder message = paddedTail message ++ (toBE 16 (8 * message.size)).toArray := by
  simp only [paddedRemainder, paddedTail, markedTail, Array.append_assoc]

private theorem beforeLength_size (message : Array UInt8) :
    (paddedTail message).size = lengthOffset message := by
  have fit := Nat.mod_lt message.size (by decide : 0 < 128)
  simp only [paddedTail, markedTail, Array.size_append, Array.size_replicate, remainder_size,
    show (#[0x80] : Array UInt8).size = 1 from rfl, lengthOffset, finalBlockCount]
  split <;> omega

private theorem markerBeforeLength (message : Array UInt8) : (remainder message).size < lengthOffset message := by
  have fit := Nat.mod_lt message.size (by decide : 0 < 128)
  rw [remainder_size, lengthOffset, finalBlockCount]
  split <;> omega

private theorem markedSize (message : Array UInt8) : (markedTail message).size = (remainder message).size + 1 := by
  simp [markedTail]

theorem remainder_byte (message : Array UInt8) (j : Nat) (bound : j < (remainder message).size) :
    (remainder message)[j]! = message[message.size / 128 * 128 + j]! := by
  have extent : message.size / 128 * 128 + j < message.size := by
    rw [remainder_size] at bound
    have identity := Nat.mod_add_div message.size 128
    omega
  rw [getElem!_pos (remainder message) j bound, getElem!_pos message _ extent]
  exact Array.getElem_extract bound

theorem padding_tailByte (message : Array UInt8) (j : Nat) (bound : j < (remainder message).size) :
    (paddedRemainder message)[j]! = (remainder message)[j]! := by
  rw [join]
  have beforeLength : j < (paddedTail message).size := by
    rw [beforeLength_size]
    exact Nat.lt_trans bound (markerBeforeLength message)
  have beforeMarker : j < (markedTail message).size := by rw [markedSize]; omega
  rw [getElem!_pos (paddedTail message ++ _) j (by rw [Array.size_append]; omega),
    getElem!_pos (remainder message) j bound, Array.getElem_append_left beforeLength]
  change ((markedTail message) ++ Array.replicate _ (0 : UInt8))[j] = _
  rw [Array.getElem_append_left beforeMarker]
  change ((remainder message) ++ #[0x80])[j] = _
  rw [Array.getElem_append_left bound]

theorem padding_markerByte (message : Array UInt8) :
    (paddedRemainder message)[(remainder message).size]! = 0x80 := by
  rw [join]
  have beforeLength : (remainder message).size < (paddedTail message).size := by
    rw [beforeLength_size]
    exact markerBeforeLength message
  have beforeMarker : (remainder message).size < (markedTail message).size := by rw [markedSize]; omega
  rw [getElem!_pos (paddedTail message ++ _) (remainder message).size (by rw [Array.size_append]; omega),
    Array.getElem_append_left beforeLength]
  change ((markedTail message) ++ Array.replicate _ (0 : UInt8))[(remainder message).size] = _
  rw [Array.getElem_append_left beforeMarker]
  change ((remainder message) ++ #[0x80])[(remainder message).size] = _
  rw [Array.getElem_append_right (Nat.le_refl _)]
  simp

theorem padding_zeroByte (message : Array UInt8) (j : Nat) (after : (remainder message).size < j)
    (before : j < lengthOffset message) : (paddedRemainder message)[j]! = 0 := by
  rw [join]
  have beforeLength : j < (paddedTail message).size := by rwa [beforeLength_size]
  have afterMarker : (markedTail message).size ≤ j := by rw [markedSize]; omega
  rw [getElem!_pos (paddedTail message ++ _) j (by rw [Array.size_append]; omega),
    Array.getElem_append_left beforeLength]
  change ((markedTail message) ++ Array.replicate _ (0 : UInt8))[j] = _
  rw [Array.getElem_append_right afterMarker]
  simp

private theorem suffixByte (front : Array UInt8) (suffix : Vector UInt8 16) (i : Fin 16) :
    (front ++ suffix.toArray)[front.size + i.val]! = suffix.get i := by
  have inside : front.size + i.val < (front ++ suffix.toArray).size := by
    rw [Array.size_append, Vector.size_toArray]
    exact Nat.add_lt_add_left i.isLt _
  rw [getElem!_pos (front ++ suffix.toArray) (front.size + i.val) inside,
    Array.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left, Vector.getElem_toArray]
  rfl

theorem padding_lengthByte (message : Array UInt8) (i : Fin 16) :
    (paddedRemainder message)[lengthOffset message + i.val]! = ((toBE 16 (8 * message.size)).get i) := by
  have padded := join message
  have start := beforeLength_size message
  calc
    _ = ((paddedTail message) ++ (toBE 16 (8 * message.size)).toArray)[(paddedTail message).size + i.val]! :=
      congrArg₂ (fun (bytes : Array UInt8) (offset : Nat) => bytes[offset + i.val]!) padded start.symm
    _ = _ := suffixByte _ _ i

def firstPadBlock (message : Array UInt8) : Block := blockAt (paddedRemainder message) 0

def lastPadBlock (message : Array UInt8) : Block :=
  blockAt (paddedRemainder message) (if message.size % 128 < 112 then 0 else 128)

theorem finalBlocks_shape (message : Array UInt8) :
    finalBlocks message = if message.size % 128 < 112 then [lastPadBlock message]
      else [firstPadBlock message, lastPadBlock message] := by
  by_cases short : message.size % 128 < 112 <;>
    simp [finalBlocks, finalBlockCount, firstPadBlock, lastPadBlock, short, List.range_succ]

theorem hash_after_padding (message : Array UInt8) (state : State)
    (prefixHash : state = (messageBlocks message).foldl (fun h block => compress block h) Crypto.Reference.SHA512Block.initial) :
    hash message =
      (compress (lastPadBlock message)
        (if message.size % 128 < 112 then state else compress (firstPadBlock message) state)).bytes := by
  rw [hash_stages, ← prefixHash, finalBlocks_shape]
  split <;> rfl

end Crypto.Reference.SHA512Digest
