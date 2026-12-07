import Proofs.SHA512Blocks.RISCV64OrdinaryPaddingReference
import Proofs.SHA512Blocks.RISCV64OrdinaryLastTrace
import Proofs.SHA512Blocks.RISCV64OrdinaryLengthCount

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512OneShot.RISCV64 (writeEncodedLength writeEncodedLength_result clearSecondBlock)
open Crypto.HMACSHA256.ARM64 (writeWords_byte)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Reference.SHA512Digest (paddedRemainder padding_lengthByte padding_zeroByte finalBlockCount lengthOffset remainder_size)

private theorem bufFromSlot (sp : Addr) (j : Fin 128) :
    8 ≤ (sp - 320#64 + 72#64 + BitVec.ofNat 64 j.val - (sp - 432#64 + 104#64)).toNat := by
  have delta (x a b : Addr) : x + a - (x + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      x + a = a + x := by ac_rfl
      _ = (a - b + b) + x := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (x + b) := by ac_rfl
  simp only [BitVec.sub_eq_add_neg sp, BitVec.add_assoc, delta]
  revert j
  decide +kernel

private theorem keepDispatchByte {ready core before : Arm64.Memory} (p slot v : Addr)
    (written : core = ready.write64 slot v) (untouched : ready = before) (off : 8 ≤ (p - slot).toNat) :
    core.read8 p = before.read8 p :=
  read8_of_cell p ((congrArg (fun m : Arm64.Memory => m.cells p) written).trans
    ((preservesOtherWord ready slot v p off).trans (congrArg (fun m : Arm64.Memory => m.cells p) untouched)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
theorem ordinaryFirstBlockByte {base : Addr} (c : Invocation base) (long : 112 ≤ tailLength c)
    (j : Nat) (fit : j < 128) :
    let core := extraEntry (chosenState c)
    UInt8.ofBitVec (core.mem.read8 (core.reg 11#5 + BitVec.ofNat 64 j)) =
      (paddedRemainder c.message.bytes.data)[j]! := by
  let s := chosenState c
  let ready := extraBuffers s
  let core := extraEntry s
  let p := ordinaryPadBuffer c + BitVec.ofNat 64 j
  have d := ordinaryExtraDispatch c long
  have view := ordinarySelectedView c
  have prep := passBuffers_effect s
  have stack : ready.reg 2#5 = c.view.reg 2#5 - 432#64 := prep.2.1.trans view.stack
  have safe : 8 ≤ (p - (ready.reg 2#5 + 104#64)).toNat := by rw [stack]; exact bufFromSlot _ ⟨j, fit⟩
  have write : core.mem = ready.mem.write64 (ready.reg 2#5 + 104#64) (ready.reg 12#5) :=
    (extraDispatch_effect ready).2.2.2.2.2.2
  have shared := keepDispatchByte p (ready.reg 2#5 + 104#64) (ready.reg 12#5) write prep.2.2.2.2.2 safe
  have input := congrArg (· + BitVec.ofNat 64 j) d.input
  exact (congrArg UInt8.ofBitVec ((congrArg core.mem.read8 input).trans shared)).trans
    (ordinarySelectedByte c j fit (.inr long))

private theorem clearedByte (mem : Arm64.Memory) (p : Addr) (j : Nat) (fit : j < 112) :
    (Crypto.HMACSHA256.ARM64.writeWords mem p (fun _ => (0#64 : Addr)) 14).read8 (p + BitVec.ofNat 64 j) = 0#8 := by
  let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have ready := writeWords_byte mem p (fun _ => (0#64 : Addr)) 14 (j / 8) k (by omega) (by decide)
  have address : p + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (8 * (j / 8)) + BitVec.ofNat 64 k.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have same : 8 * (j / 8) + k.val = j := by dsimp [k]; have := Nat.mod_add_div j 8; omega
    rw [same]
  exact (congrArg ((Crypto.HMACSHA256.ARM64.writeWords mem p (fun _ => (0#64 : Addr)) 14).read8) address).trans
    (ready.trans (by simp))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
private theorem ordinaryLengthPrefixByte {base : Addr} (c : Invocation base) (j : Nat) (fit : j < 112) :
    let off := if tailLength c < 112 then 0 else 128
    UInt8.ofBitVec ((lengthEntry c).mem.read8 (ordinaryPadBuffer c + BitVec.ofNat 64 j)) =
      (paddedRemainder c.message.bytes.data)[off + j]! := by
  let m := c.message.bytes.data
  let atByte := ordinaryPadBuffer c + BitVec.ofNat 64 j
  by_cases short : tailLength c < 112
  · have eq : lengthEntry c = chosenState c := if_pos short
    have same := congrArg (fun u : CPU => UInt8.ofBitVec (u.mem.read8 atByte)) eq
    exact same.trans ((ordinarySelectedByte c j (by omega) (.inl fit)).trans
      (by rw [if_pos short, Nat.zero_add]))
  · have eq : lengthEntry c = extraCleared (chosenState c) := if_neg short
    let s := chosenState c
    let back := extraReturned s
    have call := ordinaryExtraSubcall c (Nat.le_of_not_gt short)
    have view := ordinarySelectedView c
    have address : back.reg 18#5 = ordinaryPadBuffer c := (call.abi.saved 3).trans
      ((extraPreservedBuffer s).trans view.buffer)
    have entire : (extraCleared s).mem =
        Crypto.HMACSHA256.ARM64.writeWords back.mem (back.reg 18#5) (fun _ => (0#64 : Addr)) 14 :=
      (clearSecondBlock back).2
    have clear : (lengthEntry c).mem.read8 atByte = 0#8 :=
      (congrArg (fun u : CPU => u.mem.read8 atByte) eq).trans
        ((congrArg (fun mem : Arm64.Memory => mem.read8 atByte) entire).trans
          ((congrArg (fun p : Addr => (Crypto.HMACSHA256.ARM64.writeWords back.mem (back.reg 18#5) (fun _ => (0#64 : Addr)) 14).read8
            (p + BitVec.ofNat 64 j)) address.symm).trans (clearedByte back.mem (back.reg 18#5) j fit)))
    have after : (Crypto.Reference.SHA512Digest.remainder m).size < 128 + j :=
      (remainder_size m).symm ▸ (Nat.mod_lt m.size (by decide : 0 < 128)).trans_le (Nat.le_add_right _ _)
    have mLong : ¬ m.size % 128 < 112 := short
    have before : 128 + j < lengthOffset m := by
      rw [lengthOffset, finalBlockCount, if_neg mLong]
      omega
    exact (congrArg UInt8.ofBitVec clear).trans (by
      rw [if_neg short, padding_zeroByte m (128 + j) after before]
      rfl)

private theorem bufferBeforeLength (p : Addr) (j : Fin 112) :
    16 ≤ (p + BitVec.ofNat 64 j.val - (p + 112#64)).toNat := by
  rw [BitVec.add_comm p, ← BitVec.sub_sub, BitVec.add_sub_cancel]
  exact (show ∀ i : Fin 112, 16 ≤ (BitVec.ofNat 64 i.val - 112#64).toNat from by decide +kernel) j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem ordinarySealedByte {base : Addr} (c : Invocation base) (j : Nat) (fit : j < 128) :
    let offset := if tailLength c < 112 then 0 else 128
    UInt8.ofBitVec ((writeEncodedLength (lengthEntry c)).mem.read8 (ordinaryPadBuffer c + BitVec.ofNat 64 j)) =
      (paddedRemainder c.message.bytes.data)[offset + j]! := by
  let s := lengthEntry c
  let done := writeEncodedLength s
  let offset := if tailLength c < 112 then 0 else 128
  let word := BitVec.ofNat 64 c.message.bytes.size
  let source := c.message.bytes.data
  have view := ordinaryLengthGeometry c
  have length := writeEncodedLength_result s word (ordinaryLengthCount c)
  have size : word.toNat = c.message.bytes.size := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.caller.memory.countFits]
  by_cases before : j < 112
  · have apart : 16 ≤ (ordinaryPadBuffer c + BitVec.ofNat 64 j - (s.reg 18#5 + 112#64)).toNat := by
      rw [show s.reg 18#5 = _ from view.buffer]
      exact bufferBeforeLength _ ⟨j, before⟩
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (length.outside _ apart))).trans
      (ordinaryLengthPrefixByte c j before)
  · let k : Fin 16 := ⟨j - 112, by omega⟩
    have delta : 112 + k.val = j := by dsimp [k]; omega
    have address : s.reg 18#5 + 112#64 + BitVec.ofNat 64 k.val = ordinaryPadBuffer c + BitVec.ofNat 64 j := by
      rw [show s.reg 18#5 = _ from view.buffer]
      change ordinaryPadBuffer c + 112#64 + _ = _
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 112 = 112#64 from rfl, ← BitVec.ofNat_add, delta]
    have index : offset + j = lengthOffset source + k.val := by
      unfold offset
      rw [lengthOffset, finalBlockCount]
      change (if source.size % 128 < 112 then 0 else 128) + j =
        (128 * (if source.size % 128 < 112 then 1 else 2) - 16) + k.val
      split <;> simp_all <;> omega
    have value := (congrArg done.mem.read8 address).symm.trans (length.written k)
    exact (congrArg UInt8.ofBitVec value).trans (by
      rw [size, index, padding_lengthByte]
      simp)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2700000 in
theorem ordinaryLastBlockByte {base : Addr} (c : Invocation base) (j : Nat) (fit : j < 128) :
    let core := lastEntry (lengthEntry c)
    let offset := if tailLength c < 112 then 0 else 128
    UInt8.ofBitVec (core.mem.read8 (core.reg 11#5 + BitVec.ofNat 64 j)) =
      (paddedRemainder c.message.bytes.data)[offset + j]! := by
  let s := lengthEntry c
  let ready := lastBuffers s
  let core := lastEntry s
  let p := ordinaryPadBuffer c + BitVec.ofNat 64 j
  have d := ordinaryLastDispatch c
  have geometry := ordinaryLengthGeometry c
  have len := writeEncodedLength_result s _ rfl
  have prep := passBuffers_effect (sealedLength s)
  have stack : ready.reg 2#5 = c.view.reg 2#5 - 432#64 := prep.2.1.trans
    ((congrArg (fun u : CPU => u.reg 2#5) (sealedLength_written s)).trans
      ((len.regs _ (.inr (.inr (.inr rfl)))).trans geometry.stack))
  have safe : 8 ≤ (p - (ready.reg 2#5 + 104#64)).toNat := by rw [stack]; exact bufFromSlot _ ⟨j, fit⟩
  have write : core.mem = ready.mem.write64 (ready.reg 2#5 + 104#64) (ready.reg 12#5) :=
    (lastDispatch_effect ready).2.2.2.2.2.2
  have shared := keepDispatchByte p (ready.reg 2#5 + 104#64) (ready.reg 12#5) write prep.2.2.2.2.2 safe
  have input := congrArg (· + BitVec.ofNat 64 j) d.input
  have same := congrArg (fun u : CPU => u.mem.read8 p) (sealedLength_written s)
  exact (congrArg UInt8.ofBitVec ((congrArg core.mem.read8 input).trans (shared.trans same))).trans
    (ordinarySealedByte c j fit)

end Crypto.SHA512Blocks.RISCV64.Caller
