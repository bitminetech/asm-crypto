import Proofs.SHA512Blocks.ARM64OrdinaryLast
import Proofs.SHA512OneShot.LengthOctets
import Proofs.SHA512OneShot.PaddingOctets

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (read8_of_cell runDecoded)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock)
open Crypto.SHA512OneShot (blockFromBytes firstPad_fromOctets lastPad_fromOctets encodedLengthMemory
  encodedLength_outside encodedLength_bytes)
open Crypto.SHA512OneShot.ARM64 (padBlock padBlock_result padBranch_effect length_effect clearIndex clearPrefix_effect)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)

theorem ordinarySelectedBytes {base : Word} (call : Invocation base) :
    (∀ j, j < call.message.bytes.size % 128 →
      call.finalSelected.mem.read8 (call.finalSelected.readReg64 .x21 + BitVec.ofNat 64 j) =
        call.message.bytes[128 * (call.message.bytes.size / 128) + j]!.toBitVec) ∧
    call.finalSelected.mem.read8 (call.finalSelected.readReg64 .x21 +
      BitVec.ofNat 64 (call.message.bytes.size % 128)) = 128#8 ∧
    (∀ j, call.message.bytes.size % 128 < j → j < 128 →
      call.finalSelected.mem.read8 (call.finalSelected.readReg64 .x21 + BitVec.ofNat 64 j) = 0#8) := by
  let padded := padBlock call.finalStart (call.lengthWord.toNat % 128)
  have built := padBlock_result call.finalStart call.lengthWord (ordinaryPaddingSite call).grants
  have selected := padBranch_effect padded call.lengthWord built.storedCount
  have memory : call.finalSelected.mem = padded.mem := selected.memory
  have buffer : call.finalSelected.readReg64 .x21 = call.finalStart.readReg64 .x21 :=
    selected.buffer.trans built.buffer
  refine ⟨?_, ?_, ?_⟩
  · intro j inside
    rw [memory, buffer]
    exact (built.message j (by simpa only [call.lengthValue] using inside)).trans (finalStart_payload call ⟨j, inside⟩)
  · rw [memory, buffer, ← call.lengthValue]
    exact built.marker
  · intro j after bound
    rw [memory, buffer]
    exact built.zeros j (by simpa only [call.lengthValue] using after) bound

private theorem arrayByte (bytes : ByteArray) (j : Nat) (inside : j < bytes.size % 128) :
    bytes[128 * (bytes.size / 128) + j]! = bytes.data[bytes.data.size / 128 * 128 + j]! := by
  have bound : 128 * (bytes.size / 128) + j < bytes.size := by
    have := Nat.mod_add_div bytes.size 128
    omega
  rw [show bytes.data.size = bytes.size from rfl, ← Nat.mul_comm 128]
  rw [getElem!_pos bytes _ bound, getElem!_pos bytes.data _ bound]
  rfl

theorem ordinaryExtraBytes {base : Word} (call : Invocation base) (long : 112 ≤ call.lengthWord.toNat % 128) :
    blockFromBytes call.extraEntryState.mem (call.extraEntryState.readReg64 .x1) =
      firstPadBlock call.message.bytes.data := by
  have selected := ordinaryFinalSelection call
  have atJump := selected.pc.trans (congrArg ((base + 464#64) + ·)
    (if_neg (Nat.not_lt.mpr long)))
  have entered := extraEntry_effect call.finalSelected atJump
  rw [show call.extraEntryState.mem = _ from entered.memory, show call.extraEntryState.readReg64 .x1 = _ from entered.data]
  have octets := ordinarySelectedBytes call
  refine firstPad_fromOctets _ _ _ (by simpa only [call.lengthValue] using long) ?_ octets.2.1 octets.2.2
  intro j inside
  exact ((congrArg UInt8.ofBitVec (octets.1 j inside)).trans (UInt8.ofBitVec_toBitVec _)).trans
    (arrayByte call.message.bytes j inside)

private theorem clearedPrefixByte (m : Arm64.Memory) (buf : Word) (j : Nat) (fits : j < 112) :
    (writeWords m buf (fun _ => 0#64) 14).read8 (buf + BitVec.ofNat 64 j) = 0#8 := by
  let i := j / 8
  let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have num : 8 * i + k.val = j := by dsimp [i, k]; omega
  have loc : buf + BitVec.ofNat 64 j = buf + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, num]
  rw [loc, writeWords_byte _ _ _ 14 i k (by dsimp [i]; omega) (by decide)]
  exact (show ∀ k : Fin 8, (0#64).extractLsb' (8 * k.val) 8 = 0#8 by decide +kernel) k

private theorem lengthSiteZeros {base : Word} (call : Invocation base)
    (long : 112 ≤ call.lengthWord.toNat % 128) (j : Nat) (fits : j < 112) :
    call.lengthSite.mem.read8 (call.lengthSite.readReg64 .x21 + BitVec.ofNat 64 j) = 0#8 := by
  let old := call.afterExtra
  let clear := runDecoded clearIndex old
  have site : call.lengthSite = clearExtraBuffer old := if_neg (Nat.not_lt.mpr long)
  have index : clear.readReg64 .x10 = 0#64 := (indexEffects old).2.1
  have effect := clearPrefix_effect clear index (clearReady old (ordinaryFinalExtra call long).clear) 14 (by decide)
  have mem : (clearExtraBuffer old).mem = _ := effect.memory
  have buf : (clearExtraBuffer old).readReg64 .x21 = _ := effect.buffer
  rw [site, mem, buf]
  exact clearedPrefixByte _ _ j fits

theorem ordinaryLastMemory {base : Word} (call : Invocation base) :
    call.lastCore.mem = encodedLengthMemory call.lengthSite.mem
      (call.lengthSite.readReg64 .x21 + 112#64) call.lengthWord := by
  have effect := shortEntry_effect call.lastPad (ordinaryLast call).paddedPC
  have written := length_effect call.lengthSite call.lengthWord (ordinaryLengthSite call).encode
  rw [show call.lastCore.mem = _ from effect.memory, show call.lastPad.mem = _ from written.memory]
  unfold encodedLengthMemory
  rw [BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem ordinaryLastBytes {base : Word} (call : Invocation base) :
    blockFromBytes call.lastCore.mem (call.lastCore.readReg64 .x1) = lastPadBlock call.message.bytes.data := by
  let t := call.lengthSite
  let p := t.readReg64 .x21
  have site := ordinaryLengthSite call
  have last := ordinaryLast call
  have callEffect := shortEntry_effect call.lastPad last.paddedPC
  have write := length_effect t call.lengthWord site.encode
  have buffer : call.lastCore.readReg64 .x1 = p := callEffect.data.trans write.buffer
  have memory := ordinaryLastMemory call
  have keep (j : Nat) (fits : j < 112) :
      call.lastCore.mem.read8 (p + BitVec.ofNat 64 j) = t.mem.read8 (p + BitVec.ofNat 64 j) := by
    apply read8_of_cell
    rw [memory]
    apply encodedLength_outside
    rw [← BitVec.sub_sub, BitVec.add_comm p, BitVec.add_sub_cancel]
    exact (show ∀ j : Fin 112, 16 ≤ (BitVec.ofNat 64 j.val - 112#64).toNat by decide +kernel) ⟨j, fits⟩
  rw [buffer]
  apply lastPad_fromOctets
  · intro short
    have same : t = call.finalSelected := if_pos (by simpa only [call.lengthValue] using short)
    have octets := ordinarySelectedBytes call
    have preserve (j : Nat) (fits : j < 112) :
        call.lastCore.mem.read8 (p + BitVec.ofNat 64 j) =
          call.finalSelected.mem.read8 (call.finalSelected.readReg64 .x21 + BitVec.ofNat 64 j) :=
      (keep j fits).trans (congrArg (fun s : Arm64.State => s.mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 j)) same)
    refine ⟨?_, (preserve _ short).trans octets.2.1, ?_⟩
    · intro j inside
      rw [preserve j (inside.trans short)]
      exact ((congrArg UInt8.ofBitVec (octets.1 j inside)).trans (UInt8.ofBitVec_toBitVec _)).trans
        (arrayByte call.message.bytes j inside)
    · intro j after fits
      exact (preserve j fits).trans (octets.2.2 j after (fits.trans (by decide)))
  · intro long j fits
    exact (keep j fits).trans (lengthSiteZeros call (by simpa only [call.lengthValue] using long) j fits)
  · intro i
    rw [memory, BitVec.ofNat_add, ← BitVec.add_assoc]
    have byte := encodedLength_bytes t.mem (p + 112#64) call.lengthWord i
    rw [call.lengthValue] at byte
    exact (congrArg UInt8.ofBitVec byte).trans (UInt8.ofBitVec_toBitVec _)

end Crypto.SHA512Blocks.ARM64.Caller
