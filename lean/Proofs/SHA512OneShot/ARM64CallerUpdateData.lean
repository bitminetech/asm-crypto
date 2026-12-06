import Proofs.SHA512OneShot.ARM64CallerBlocks
import Proofs.SHA512OneShot.ARM64UpdateData
import Proofs.SHA512OneShot.TailAddress

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem callerTail_keepsReadable {base : Word} (call : Invocation base) (address : Word) (bytes : Nat)
    (grant : call.blockFront.mem.canRead address bytes = true) :
    (updateTailEntry (messageBlocks call.message.bytes.data) call.blockFront).mem.canRead address bytes = true := by
  let s := call.blockFront
  let blocks := messageBlocks call.message.bytes.data
  let gate := updateGate s
  let body := updateAfterBlocks blocks s
  have entered := updateBlockGate_effect s
  have args := tailArguments_effect body
  have mem := fullCall_effect gate
  rw [show (updateTailEntry blocks s).mem = body.mem from args.memory]
  by_cases empty : blocks = []
  · change (updateAfterBlocks blocks s).mem.canRead address bytes = true
    rw [updateAfterBlocks, if_pos ((List.isEmpty_iff).mpr empty),
      show gate.mem = _ from entered.memory]
    exact grant
  · obtain ⟨_, native⟩ := callerUpdateCompressorPath call empty
    change (updateAfterBlocks blocks s).mem.canRead address bytes = true
    rw [updateAfterBlocks, if_neg (by simpa [List.isEmpty_iff] using empty)]
    apply native.keepsReadable
    rw [show (updateBlockEntry s).mem = _ from mem.memory, show gate.mem = _ from entered.memory]
    exact grant

theorem callerTail_keepsWritable {base : Word} (call : Invocation base) (address : Word) (bytes : Nat)
    (grant : call.blockFront.mem.canWrite address bytes = true) :
    (updateTailEntry (messageBlocks call.message.bytes.data) call.blockFront).mem.canWrite address bytes = true := by
  let s := call.blockFront
  let blocks := messageBlocks call.message.bytes.data
  let gate := updateGate s
  let body := updateAfterBlocks blocks s
  have entered := updateBlockGate_effect s
  have args := tailArguments_effect body
  have mem := fullCall_effect gate
  rw [show (updateTailEntry blocks s).mem = body.mem from args.memory]
  by_cases empty : blocks = []
  · change (updateAfterBlocks blocks s).mem.canWrite address bytes = true
    rw [updateAfterBlocks, if_pos ((List.isEmpty_iff).mpr empty),
      show gate.mem = _ from entered.memory]
    exact grant
  · obtain ⟨_, native⟩ := callerUpdateCompressorPath call empty
    change (updateAfterBlocks blocks s).mem.canWrite address bytes = true
    rw [updateAfterBlocks, if_neg (by simpa [List.isEmpty_iff] using empty)]
    apply native.keepsWritable
    rw [show (updateBlockEntry s).mem = _ from mem.memory, show gate.mem = _ from entered.memory]
    exact grant

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem callerUpdateData {base : Word} (call : Invocation base) :
    UpdateDataInput call.blockFront (messageBlocks call.message.bytes.data) := by
  let s := call.blockFront
  let root := call.memory.frame.base
  let blocks := messageBlocks call.message.bytes.data
  have native := callerBlockSite call
  have ready := callerUpdateFront call
  have front := updateFront_effect _ _ ready.ready
  obtain ⟨_, path⟩ := ready.path
  have length : (s.readReg64 .x21).toNat % 128 = call.message.bytes.size % 128 := by
    rw [show s.readReg64 .x21 = _ from native.length, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt call.caller.memory.countFits]
  have work : s.sp - 640#64 = root := by
    rw [show s.sp = _ from native.stack, BitVec.sub_sub]
    rfl
  have hash : s.readReg64 .x19 = root + 736#64 := by
    rw [show s.readReg64 .x19 = _ from native.context]
    change call.view.sp - 304#64 = call.view.sp - 1040#64 + 736#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have buf : s.readReg64 .x19 + 72#64 = root + 808#64 := by rw [hash, BitVec.add_assoc]; rfl
  have position (i : Nat) :
      s.readReg64 .x20 + (BitVec.ofNat 64 blocks.length <<< 7) + BitVec.ofNat 64 i =
        (call.memory.payload call.message).base + BitVec.ofNat 64 (128 * blocks.length + i) := by
    rw [show s.readReg64 .x20 = _ from native.source, fullBlockBytes call.message call.caller.memory.countFits,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have byteIndex (i : Fin ((s.readReg64 .x21).toNat % 128)) :
      128 * blocks.length + i.val < call.message.bytes.size :=
    tailInPayload call.message i.val (length ▸ i.isLt)
  refine ⟨callerUpdateBlocks call, ?_, ?_, ?_⟩
  · intro i
    rw [position]
    apply callerTail_keepsReadable call
    rw [show s.mem = _ from front.memory]
    exact Crypto.ARM64.Imported.canRead_write64 _ _ _ _ _ (path.keepsReadable _ _
      (call.spanRead _ call.caller.memory.payload_valid (fun _ h => .inr (.inl h)) _ 1 (by
        have := byteIndex i
        change 128 * blocks.length + i.val + 1 ≤ call.message.bytes.size
        omega)))
  · intro i
    rw [buf, BitVec.add_assoc, ← show BitVec.ofNat 64 808 = 808#64 from rfl, ← BitVec.ofNat_add]
    apply callerTail_keepsWritable call
    rw [show s.mem = _ from front.memory, Crypto.ARM64.Imported.canWrite_write64]
    exact path.keepsWritable _ _ (call.spanWrite _ call.caller.memory.frameValid (fun _ h => .inr h) _ 1 (by
      have bound : i.val < call.message.bytes.size % 128 := length ▸ i.isLt
      have := Nat.mod_lt call.message.bytes.size (by decide : 0 < 128)
      change 808 + i.val + 1 ≤ 1040
      omega))
  · intro i
    let p := s.readReg64 .x20 + (BitVec.ofNat 64 blocks.length <<< 7) + BitVec.ofNat 64 i.val
    have outside : 1040 ≤ (p - root).toNat := by
      apply call.caller.memory.frame_outside
      left
      apply call.caller.memory.payload_inside
      rw [show p = _ from position i.val]
      exact caller_region_contains_offset _ call.caller.memory.payload_valid _ (byteIndex i)
    change (blocks ≠ [] → 640 ≤ (p - (s.sp - 640#64)).toNat) ∧
      64 ≤ (p - s.readReg64 .x19).toNat ∧ (s.readReg64 .x21).toNat % 128 ≤ (p - (s.readReg64 .x19 + 72#64)).toNat
    rw [work, buf, hash, length]
    refine ⟨fun _ => (by decide : 640 ≤ 1040).trans outside,
      Crypto.SHA512OneShot.frameOffset _ _ 736 1040 64 (by decide) (by decide) outside,
      Crypto.SHA512OneShot.frameOffset _ _ 808 1040 _ (by decide) ?_ outside⟩
    have := Nat.mod_lt call.message.bytes.size (by decide : 0 < 128)
    omega

end Crypto.SHA512OneShot.ARM64
