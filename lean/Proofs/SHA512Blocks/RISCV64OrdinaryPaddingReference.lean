import Proofs.SHA512Blocks.RISCV64OrdinaryTailReference
import Proofs.SHA512Blocks.RISCV64OrdinarySelectedState
import Proofs.SHA512OneShot.RISCV64PadBlock
import Reference.SHA512PaddingLayout

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr)
open Crypto.SHA512Block.RISCV64 (seedBuffer)
open Crypto.SHA512OneShot.RISCV64 (padBlock padBlock_effect)
open Crypto.Reference.SHA512Digest (remainder_size paddedRemainder padding_tailByte padding_markerByte padding_zeroByte
  lengthOffset finalBlockCount)

abbrev ordinaryPadBuffer {base : Addr} (c : Invocation base) :=
  c.view.reg 2#5 - 320#64 + 72#64

private theorem byteBeforeLength (message : Array UInt8) (j : Nat) (fit : j < 128)
    (condition : j < 112 ∨ 112 ≤ message.size % 128) : j < lengthOffset message := by
  rw [lengthOffset, finalBlockCount]
  split <;> omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem ordinarySelectedByte {base : Addr} (c : Invocation base) (j : Nat) (fit : j < 128)
    (before : j < 112 ∨ 112 ≤ tailLength c) :
    UInt8.ofBitVec ((chosenState c).mem.read8 (ordinaryPadBuffer c + BitVec.ofNat 64 j)) =
      (paddedRemainder c.message.bytes.data)[j]! := by
  let source := c.message.bytes.data
  let count := BitVec.ofNat 64 c.message.bytes.size
  have size : count.toNat = c.message.bytes.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.caller.memory.countFits]
  have rem : (Crypto.Reference.SHA512Digest.remainder source).size = tailLength c := remainder_size source
  have padded : padDone c = padBlock (markEntry c) (count.toNat % 128) := by
    rw [size]
    rfl
  have pass := padBlock_effect (markEntry c) count (ordinaryFinalCount c)
  have same : (chosenState c).mem = (padDone c).mem :=
    (chooseEffect (padDone c) count (ordinaryPaddedView c).count).2.1
  have pointer : seedBuffer (markEntry c) = ordinaryPadBuffer c :=
    congrArg (· + 72#64) (markEntryGeometry c).2.1
  have value : (chosenState c).mem.read8 (ordinaryPadBuffer c + BitVec.ofNat 64 j) =
      (padBlock (markEntry c) (count.toNat % 128)).mem.read8 (seedBuffer (markEntry c) + BitVec.ofNat 64 j) :=
    (congrArg (fun m : Arm64.Memory => m.read8 (ordinaryPadBuffer c + BitVec.ofNat 64 j)) same).trans
      ((congrArg (fun s : CPU => s.mem.read8 (ordinaryPadBuffer c + BitVec.ofNat 64 j)) padded).trans
        (congrArg (fun p : Addr => (padBlock (markEntry c) (count.toNat % 128)).mem.read8 (p + BitVec.ofNat 64 j))
          pointer.symm))
  by_cases data : j < tailLength c
  · have present : j < (Crypto.Reference.SHA512Digest.remainder source).size := rem.symm ▸ data
    have arr : 128 * (c.message.bytes.size / 128) + j < source.size := by
      have bound := Nat.mod_add_div c.message.bytes.size 128
      change j < c.message.bytes.size % 128 at data
      change 128 * (c.message.bytes.size / 128) + j < c.message.bytes.size
      omega
    have original : c.message.bytes[128 * (c.message.bytes.size / 128) + j]! =
        (Crypto.Reference.SHA512Digest.remainder source)[j]! := by
      rw [getElem!_pos c.message.bytes _ arr, getElem!_pos _ j present]
      simpa only [source, Nat.mul_comm 128] using (Array.getElem_extract present).symm
    have native := value.trans ((pass.message j (by rw [size]; exact data)).trans (ordinaryMarkedTail c j data))
    exact (congrArg UInt8.ofBitVec native).trans (original.trans (padding_tailByte source j present).symm)
  · by_cases atMarker : j = tailLength c
    · subst j
      have native := value.trans (by
        have sameCount : count.toNat % 128 = tailLength c := congrArg (· % 128) size
        exact (congrArg (fun k : Nat => (padBlock (markEntry c) (count.toNat % 128)).mem.read8
          (seedBuffer (markEntry c) + BitVec.ofNat 64 k)) sameCount).symm.trans pass.marker)
      exact (congrArg UInt8.ofBitVec native).trans
        ((congrArg (fun k : Nat => (paddedRemainder source)[k]!) rem).symm.trans (padding_markerByte source)).symm
    · have after : (Crypto.Reference.SHA512Digest.remainder source).size < j := by rw [rem]; omega
      have permitted : j < lengthOffset source := byteBeforeLength source j fit before
      have clear : count.toNat % 128 < j := by rw [size]; rw [rem] at after; exact after
      have native := value.trans (pass.zeroes j clear fit)
      exact (congrArg UInt8.ofBitVec native).trans (padding_zeroByte source j after permitted).symm

end Crypto.SHA512Blocks.RISCV64.Caller
