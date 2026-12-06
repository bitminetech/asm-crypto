import Proofs.SHA512OneShot.RISCV64FinalizeBody
import Proofs.SHA512OneShot.RISCV64MessageInput
import Reference.SHA512PaddingLayout

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256.ARM64 (writeWords_byte)
open Crypto.ARM64.Imported (address_delta read8_of_cell)
open Crypto.SHA512Block.RISCV64 (enterSeedCompressor_effect)
open Crypto.SHA512Block.RISCV64 (seedBuffer messageWord)
open Crypto.Reference.SHA512Digest (remainder remainder_size paddedRemainder padding_size lengthOffset
  firstPadBlock lastPadBlock padding_tailByte padding_markerByte padding_zeroByte padding_lengthByte finalBlockCount)

private theorem countBeforeBuffer (base : Addr) (j : Fin 8) :
    128 ≤ (base + 64#64 + BitVec.ofNat 64 j.val - (base + 72#64)).toNat := by
  rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm base, BitVec.add_sub_cancel]
  exact (show ∀ j : Fin 8, 128 ≤ (64#64 + BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) j

theorem padBlock_preservesCount (s : CPU) (count : BitVec 64)
    (value : s.mem.read64 (s.reg 10#5 + 64#64) = count) :
    let padded := padBlock s (count.toNat % 128)
    padded.mem.read64 (padded.reg 8#5 + 64#64) = count := by
  let padded := padBlock s (count.toNat % 128)
  have built := padBlock_effect s count value
  change padded.mem.read64 (padded.reg 8#5 + 64#64) = count
  rw [← value, show padded.reg 8#5 = _ from built.context]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  apply built.outside
  exact countBeforeBuffer _ j

theorem prepFinalLength_preservesCount (s : CPU) (count : BitVec 64) (first : Crypto.Reference.SHA512Block.Block)
    (value : s.mem.read64 (s.reg 10#5 + 64#64) = count)
    (extra : 112 ≤ count.toNat % 128 → CompressorInput (padExtraEntry (padBlock s (count.toNat % 128))) [first])
    (frame : ∀ j : Fin 8, 112 ≤ count.toNat % 128 →
      Crypto.SHA512Block.RISCV64.outsideFrame (padExtraEntry (padBlock s (count.toNat % 128)))
        (s.reg 10#5 + 64#64 + BitVec.ofNat 64 j.val)) :
    let ready := finalLengthEntry s (count.toNat % 128)
    ready.mem.read64 (ready.reg 8#5 + 64#64) = count := by
  let padded := padBlock s (count.toNat % 128)
  let ready := finalLengthEntry s (count.toNat % 128)
  have built := padBlock_effect s count value
  have saved := padBlock_preservesCount s count value
  have route := prepFinalLength_effect padded count saved first extra
  have same : ready.reg 8#5 = padded.reg 8#5 := route.context
  change ready.mem.read64 (ready.reg 8#5 + 64#64) = count
  have keptCount : padded.mem.read64 (padded.reg 8#5 + 64#64) = count := saved
  rw [same, ← keptCount]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  have address : padded.reg 8#5 + 64#64 + BitVec.ofNat 64 j.val =
      s.reg 10#5 + 64#64 + BitVec.ofNat 64 j.val := by
    rw [show padded.reg 8#5 = _ from built.context]
  have hashApart : 64 ≤ (padded.reg 8#5 + 64#64 + BitVec.ofNat 64 j.val - padded.reg 8#5).toNat := by
    rw [BitVec.add_assoc, BitVec.add_comm (padded.reg 8#5), BitVec.add_sub_cancel]
    exact (show ∀ j : Fin 8, 64 ≤ (64#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) j
  have bufferApart : 112 ≤ (padded.reg 8#5 + 64#64 + BitVec.ofNat 64 j.val - padded.reg 18#5).toNat := by
    rw [address, show padded.reg 18#5 = _ from built.buffer]
    exact (by decide : 112 ≤ 128).trans (countBeforeBuffer _ j)
  exact prepFinalLength_outside padded count saved first extra _ (by rw [address]; exact frame j)
    hashApart bufferApart

set_option maxRecDepth 8192 in
theorem firstPadBlock_words (s : CPU) (message : Array UInt8) (count : BitVec 64)
    (value : s.mem.read64 (s.reg 10#5 + 64#64) = count) (size : count.toNat = message.size)
    (tail : MessageBytes s.mem (seedBuffer s) (remainder message))
    (long : 112 ≤ message.size % 128) (i : Fin 16) :
    let extra := padExtraEntry (padBlock s (count.toNat % 128))
    messageWord extra.mem (extra.reg 11#5) i.val = (firstPadBlock message).get i := by
  let padded := padBlock s (count.toNat % 128)
  let branch := padDecision padded
  let extra := padExtraEntry padded
  have built := padBlock_effect s count value
  have sizeRemainder : (remainder message).size = count.toNat % 128 := (remainder_size message).trans (by rw [size])
  have countPreserved : padded.mem.read64 (padded.reg 8#5 + 64#64) = count :=
    padBlock_preservesCount s count value
  have selected := paddingDecision_effect padded count countPreserved
  have called := extraBlockCall_effect branch
  have address : extra.reg 11#5 = seedBuffer s := called.input.trans (selected.buffer.trans built.buffer)
  have memory : extra.mem = padded.mem := called.memory.trans selected.memory
  change messageWord extra.mem (extra.reg 11#5) i.val = (firstPadBlock message).get i
  rw [address, memory]
  have countLong : ¬ message.size % 128 < 112 := by omega
  have room : 128 ≤ (paddedRemainder message).size := by
    rw [padding_size, finalBlockCount, if_neg countLong]
    decide
  apply blockWords padded.mem (seedBuffer s) (paddedRemainder message) 0 (by omega)
  intro j fits
  simp only [Nat.zero_add]
  by_cases fromMessage : j < (remainder message).size
  · rw [padding_tailByte message j fromMessage]
    have before : j < count.toNat % 128 := by rwa [sizeRemainder] at fromMessage
    rw [show padded.mem.read8 (seedBuffer s + BitVec.ofNat 64 j) = _ from built.message j before]
    rw [getElem!_pos (remainder message) j fromMessage]
    exact tail j fromMessage
  · by_cases atMarker : j = (remainder message).size
    · subst j
      rw [padding_markerByte, sizeRemainder]
      exact congrArg UInt8.ofBitVec built.marker
    · have after : (remainder message).size < j := by omega
      have before : j < lengthOffset message := by
        rw [lengthOffset, finalBlockCount, if_neg countLong]
        omega
      rw [padding_zeroByte message j after before,
        show padded.mem.read8 (seedBuffer s + BitVec.ofNat 64 j) = _ from built.zeroes j (by rwa [← sizeRemainder]) fits]
      rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem lastPadBlock_words (s : CPU) (message : Array UInt8) (count : BitVec 64)
    (value : s.mem.read64 (s.reg 10#5 + 64#64) = count) (size : count.toNat = message.size)
    (tail : MessageBytes s.mem (seedBuffer s) (remainder message))
    (paddedCount : (padBlock s (count.toNat % 128)).mem.read64
        ((padBlock s (count.toNat % 128)).reg 8#5 + 64#64) = count)
    (extra : 112 ≤ count.toNat % 128 → CompressorInput
      (padExtraEntry (padBlock s (count.toNat % 128))) [firstPadBlock message])
    (lengthCount : (finalLengthEntry s (count.toNat % 128)).mem.read64
      ((finalLengthEntry s (count.toNat % 128)).reg 8#5 + 64#64) = count) (i : Fin 16) :
    let call := digestCall (finalLengthEntry s (count.toNat % 128))
    messageWord call.mem (call.reg 11#5) i.val = (lastPadBlock message).get i := by
  let n := count.toNat % 128
  let padded := padBlock s n
  let prepared := finalLengthEntry s n
  let finished := writeEncodedLength prepared
  let call := digestCall prepared
  let offset := if message.size % 128 < 112 then 0 else 128
  have pad := padBlock_effect s count value
  have shape := prepFinalLength_effect padded count paddedCount (firstPadBlock message) extra
  have stored := writeEncodedLength_result prepared count lengthCount
  have c := enterSeedCompressor_effect finished
  have base : prepared.reg 18#5 = seedBuffer s := shape.buffer.trans pad.buffer
  have ptr : call.reg 11#5 = seedBuffer s :=
    c.buffer.trans ((stored.regs _ (Or.inr (Or.inr (Or.inl rfl)))).trans base)
  have span : offset + 128 ≤ (paddedRemainder message).size := by
    rw [padding_size, finalBlockCount]
    dsimp [offset]
    split <;> omega
  have beforeLength : lengthOffset message = offset + 112 := by
    rw [lengthOffset, finalBlockCount]
    dsimp [offset]
    split <;> omega
  have sizeRemainder : (remainder message).size = n := (remainder_size message).trans (by simp [n, size])
  have byteBeforeLength (j : Nat) (small : j < 112) :
      finished.mem.read8 (seedBuffer s + BitVec.ofNat 64 j) =
        prepared.mem.read8 (seedBuffer s + BitVec.ofNat 64 j) := by
    apply read8_of_cell
    apply stored.outside
    rw [base, ← BitVec.sub_sub, BitVec.add_comm (seedBuffer s), BitVec.add_sub_cancel]
    have bound : ∀ k : Fin 112, 16 ≤ (BitVec.ofNat 64 k.val - 112#64).toNat := by decide +kernel
    exact bound ⟨j, small⟩
  change messageWord call.mem (call.reg 11#5) i.val = (lastPadBlock message).get i
  rw [ptr, show call.mem = finished.mem from c.memory]
  apply blockWords finished.mem (seedBuffer s) (paddedRemainder message) offset span
  intro j fits
  by_cases lengthByte : 112 ≤ j
  · let k : Fin 16 := ⟨j - 112, by omega⟩
    have off : offset + j = lengthOffset message + k.val := by dsimp [k]; rw [beforeLength]; omega
    have atByte : seedBuffer s + BitVec.ofNat 64 j =
        prepared.reg 18#5 + 112#64 + BitVec.ofNat 64 k.val := by
      rw [base, BitVec.add_assoc, ← show BitVec.ofNat 64 112 = 112#64 from rfl, ← BitVec.ofNat_add]
      have byteOffset : 112 + k.val = j := by dsimp [k]; omega
      rw [byteOffset]
    rw [atByte, show finished.mem.read8 _ = _ from stored.written k, off, padding_lengthByte]
    rw [size]
  · have small : j < 112 := by omega
    rw [byteBeforeLength j small]
    have select := paddingDecision_effect padded count paddedCount
    by_cases short : n < 112
    · have isShort : message.size % 128 < 112 := by simpa [n, size] using short
      have useSmall : offset = 0 := if_pos isShort
      have memory : prepared.mem = padded.mem := by
        rw [show prepared = prepFinalLength padded n from rfl, prepFinalLength, if_pos short]
        exact select.memory
      rw [useSmall, Nat.zero_add, memory]
      by_cases fromMessage : j < (remainder message).size
      · rw [padding_tailByte message j fromMessage]
        have before : j < n := by rwa [sizeRemainder] at fromMessage
        rw [show padded.mem.read8 (seedBuffer s + BitVec.ofNat 64 j) = _ from pad.message j before]
        rw [getElem!_pos (remainder message) j fromMessage]
        exact tail j fromMessage
      · by_cases atMarker : j = (remainder message).size
        · subst j
          rw [padding_markerByte, sizeRemainder]
          exact congrArg UInt8.ofBitVec pad.marker
        · have after : (remainder message).size < j := by omega
          have before : j < lengthOffset message := by rw [beforeLength, useSmall]; omega
          rw [padding_zeroByte message j after before,
            show padded.mem.read8 _ = _ from pad.zeroes j (by change n < j; rwa [← sizeRemainder]) fits]
          rfl
    · have isLong : ¬ message.size % 128 < 112 := by simpa [n, size] using short
      have useLarge : offset = 128 := if_neg isLong
      let second := padExtraReturn padded
      have actual : prepared = clearPrefix (Crypto.Poly1305.RISCV64.execute clearSetup second) 14 := by
        rw [show prepared = prepFinalLength padded n from rfl, prepFinalLength, if_neg short]
      have retained : prepared.reg 18#5 = second.reg 18#5 := by
        rw [actual]
        exact clearSecondBlock_keeps second _ (by decide) (by decide) (by decide)
      have cleared := (clearSecondBlock second).2
      have word := writeWords_byte second.mem (second.reg 18#5) (fun _ => (0#64 : Addr))
        14 (j / 8) ⟨j % 8, Nat.mod_lt _ (by decide)⟩ (by omega) (by decide)
      have address : seedBuffer s + BitVec.ofNat 64 j =
          second.reg 18#5 + BitVec.ofNat 64 (8 * (j / 8)) + BitVec.ofNat 64 (j % 8) := by
        rw [← retained, base, BitVec.add_assoc, ← BitVec.ofNat_add]
        have within := Nat.mod_add_div j 8
        have same : 8 * (j / 8) + j % 8 = j := by omega
        rw [same]
      have zero : prepared.mem.read8 (seedBuffer s + BitVec.ofNat 64 j) = 0#8 := by
        rw [actual, cleared, address]
        simpa [BitVec.extractLsb'] using word
      have after : (remainder message).size < offset + j := by
        rw [remainder_size, useLarge]
        have bound := Nat.mod_lt message.size (by decide : 0 < 128)
        omega
      have before : offset + j < lengthOffset message := by rw [beforeLength]; omega
      rw [zero, padding_zeroByte message _ after before]
      rfl

end Crypto.SHA512OneShot.RISCV64
