import Proofs.P256PointLoad.OtherWorkingMemory
import Proofs.P256PointLoad.ByteView

namespace Crypto.P256.PointLoad

open Crypto.P256.PointLoad.ARM64 (Slot SlotValues setSlot)
open Crypto.Kzg.FrFromDigest (digestWords)

def coordinateSlot (second : Bool) : Slot := if second then .localY else .localX

def coordinateOffset (second : Bool) : Nat := if second then 32 else 0

def coordinateNumber (memory : Arm64.Memory) (input : BitVec 64) (second : Bool) : Nat :=
  (digestWords memory (input + BitVec.ofNat 64 (if second then 33 else 1))).value

def initialSlots : SlotValues := fun _ => none

theorem initial_holds (work : WorkingMemory) (memory : Arm64.Memory) : work.Holds memory initialSlots :=
  fun _ _ h => nomatch h

theorem record_word {work : WorkingMemory} (valid : work.Valid) (memory : Arm64.Memory)
    {known : SlotValues} (before : work.Holds memory known) (slotToWrite : Slot)
    (words : Crypto.P256.ModAdd.Words) {value : Nat} (number : words.value = value) (bound : value < prime) :
    work.Holds (Crypto.P256.ModAdd.ARM64.writeLimbs memory (work.slot slotToWrite).base words)
      (setSlot known slotToWrite value) := by
  intro slot measured found
  rw [valid.words_written]
  by_cases hit : slot = slotToWrite
  · simp only [setSlot, if_pos hit, Option.some.injEq] at found
    rw [if_pos hit, number, found]
    exact ⟨rfl, found ▸ bound⟩
  · rw [if_neg hit]
    simp only [setSlot, if_neg hit] at found
    exact before _ _ found

theorem reference_at_bytes (memory : Arm64.Memory) (input : BitVec 64) :
    reference (bytesAt memory input) =
      if memory.read8 input = 4#8 ∧ coordinateNumber memory input false < prime ∧
        coordinateNumber memory input true < prime ∧ onCurve (coordinateNumber memory input false)
          (coordinateNumber memory input true) = true
      then some (fieldBytes (coordinateNumber memory input false) ++
        fieldBytes (coordinateNumber memory input true) ++ fieldBytes 1)
      else none := by
  have tag : UInt8.ofBitVec (memory.read8 input) = 4 ↔ memory.read8 input = 4#8 := by
    exact ⟨congrArg UInt8.toBitVec, fun h => by rw [h]; rfl⟩
  unfold reference
  rw [coordinates_at, tag_at]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, tag, and_assoc]
  rfl

def output_bytes (memory : Arm64.Memory) (point : BitVec 64) : Vector UInt8 96 :=
  let words := Crypto.P256.ModAdd.ARM64.readLimbs memory
  EthLib.Base.ByteOrder.toLE 32 (words point).value ++
    EthLib.Base.ByteOrder.toLE 32 (words (point + 32#64)).value ++
    EthLib.Base.ByteOrder.toLE 32 (words (point + 64#64)).value

theorem WorkingMemory.Computed.output {work : WorkingMemory} {mem : Arm64.Memory} {x y : Nat}
    (result : work.Computed mem x y) :
    output_bytes mem work.point.base = fieldBytes x ++ fieldBytes y ++ fieldBytes 1 := by
  have xValue : (Crypto.P256.ModAdd.ARM64.readLimbs mem work.point.base).value = montgomery x := by
    simpa only [WorkingMemory.words, WorkingMemory.slot, WorkingMemory.buffer, ARM64.Slot.owner, ARM64.Slot.offset,
      Crypto.HMACSHA256.regionSlice, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using result.xValue
  have yValue := result.yValue
  have zValue := result.zValue
  have field (v : Nat) : EthLib.Base.ByteOrder.toLE 32 (montgomery v) = fieldBytes v := by
    have radix : Crypto.P256.ModMul.radix = 2 ^ 256 := by decide +kernel
    simp only [montgomery, radix, fieldBytes]
  simp only [WorkingMemory.words, WorkingMemory.slot, WorkingMemory.buffer, ARM64.Slot.owner, ARM64.Slot.offset,
    Crypto.HMACSHA256.regionSlice, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at yValue zValue
  simp only [output_bytes, xValue, yValue, zValue, field]

theorem input_tag_congr {left right : Arm64.Memory} {a b : BitVec 64}
    (key : bytesAt left a = bytesAt right b) : left.read8 a = right.read8 b := by
  have tag : (bytesAt left a)[0] = (bytesAt right b)[0] := congrArg (fun bytes : Vector UInt8 65 => bytes[0]) key
  rw [tag_at, tag_at] at tag
  exact congrArg UInt8.toBitVec tag

theorem input_coordinate_congr {left right : Arm64.Memory} {a b : BitVec 64}
    (key : bytesAt left a = bytesAt right b) (second : Bool) :
    coordinateNumber left a second = coordinateNumber right b second := by
  have values := congrArg coordinates key
  rw [coordinates_at, coordinates_at] at values
  cases second
  · exact congrArg Prod.fst values
  · exact congrArg Prod.snd values

end Crypto.P256.PointLoad
