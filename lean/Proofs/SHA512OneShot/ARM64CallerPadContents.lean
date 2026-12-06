import Proofs.SHA512OneShot.ARM64CallerFinalData
import Proofs.SHA512OneShot.PaddingOctets
import Proofs.SHA512OneShot.TailAddress

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta read8_of_cell)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem callerLengthFit {base : Word} (call : Invocation base) :
    (BitVec.ofNat 64 call.message.bytes.size).toNat % 128 = call.message.bytes.size % 128 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.caller.memory.countFits]

private theorem frontLengthFit {base : Word} (call : Invocation base) :
    (call.blockFront.readReg64 .x21).toNat % 128 = call.message.bytes.size % 128 := by
  rw [show call.blockFront.readReg64 .x21 = _ from (callerBlockSite call).length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.caller.memory.countFits]

private theorem offsetFrame (sp width off : Word) (sum : width + off = 1040#64) :
    sp - width = sp - 1040#64 + off := by rw [← sum, ← BitVec.sub_sub, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
theorem callerFinalizeTail {base : Word} (call : Invocation base) (j : Nat) (inside : j < call.message.bytes.size % 128) :
    UInt8.ofBitVec ((callerFinalizeStarted call.view call.message).mem.read8
      (call.view.sp - 304#64 + 72#64 + BitVec.ofNat 64 j)) =
      call.message.bytes.data[call.message.bytes.size / 128 * 128 + j]! := by
  let f := call.blockFront
  let blocks := messageBlocks call.message.bytes.data
  let p := call.view.sp - 304#64 + 72#64 + BitVec.ofNat 64 j
  have front := callerBlockSite call
  have body := updateBody_result f blocks (callerUpdateData call)
  have offset : p = (call.view.sp - 400#64) + BitVec.ofNat 64 (168 + j) := by
    unfold p
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 1
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have keeps : (callerFinalizeStarted call.view call.message).mem.cells p =
      (callerUpdateBody call.view call.message).mem.cells p := by
    apply finalStarted_keepsCell call
    rw [(callerFinalizeSite call).entryStack, BitVec.sub_sub, show 304#64 + 96#64 = 400#64 from rfl,
      offset, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 168 + j < 2^64)]
    omega
  let k : Fin ((f.readReg64 .x21).toNat % 128) := ⟨j, (frontLengthFit call).symm ▸ inside⟩
  have fromBody := body.tail k
  have payload : f.readReg64 .x20 = (call.memory.payload call.message).base := front.source
  have found : f.readReg64 .x20 + (BitVec.ofNat 64 blocks.length <<< 7) + BitVec.ofNat 64 k.val =
      (call.memory.payload call.message).base + BitVec.ofNat 64 (128 * blocks.length + j) := by
    rw [payload, fullBlockBytes call.message call.caller.memory.countFits, BitVec.add_assoc, ← BitVec.ofNat_add]
  have mem : Crypto.SHA512OneShot.RISCV64.MessageBytes f.mem (call.memory.payload call.message).base
      call.message.bytes.data := (callerCompressorMemory call).payloadBytes
  change UInt8.ofBitVec ((callerFinalizeStarted call.view call.message).mem.read8 p) = _
  rw [read8_of_cell _ keeps]
  rw [show f.readReg64 .x19 = _ from front.context, show k.val = j from rfl, found] at fromBody
  rw [show (callerUpdateBody call.view call.message).mem.read8 p = _ from fromBody]
  have ins := tailInPayload call.message j inside
  rw [mem _ ins]
  have index : 128 * blocks.length + j = call.message.bytes.size / 128 * 128 + j := by
    rw [show blocks.length = call.message.bytes.size / 128 from messageBlocks_length _, Nat.mul_comm 128]
  exact (getElem!_pos call.message.bytes.data (128 * blocks.length + j) ins).symm.trans
    (congrArg (fun k => call.message.bytes.data[k]!) index)


theorem callerUpdateBodyOutside {base : Word} (call : Invocation base) (p : Word)
    (beyond : 1040 ≤ (p - call.memory.frame.base).toNat) :
    (callerUpdateBody call.view call.message).mem.cells p = call.blockFront.mem.cells p := by
  let f := call.blockFront
  let blocks := messageBlocks call.message.bytes.data
  have native := callerBlockSite call
  have body := updateBody_result f blocks (callerUpdateData call)
  have work : f.sp - 640#64 = call.memory.frame.base := by
    rw [show f.sp = _ from native.stack, BitVec.sub_sub]; rfl
  have hash : f.readReg64 .x19 = call.memory.frame.base + 736#64 :=
    native.context.trans (offsetFrame _ 304#64 736#64 rfl)
  have buf : f.readReg64 .x19 + 72#64 = call.memory.frame.base + 808#64 := by
    rw [hash, BitVec.add_assoc]; rfl
  have enough := Nat.mod_lt (f.readReg64 .x21).toNat (by decide : 0 < 128)
  exact body.outside p (fun _ => by rw [work]; exact (by decide : 640 ≤ 1040).trans beyond)
    (by rw [hash]; exact frameOffset p _ 736 1040 64 (by decide) (by decide) beyond)
    (by rw [buf]; exact frameOffset p _ 808 1040 _ (by decide) (by omega) beyond)

set_option maxRecDepth 8192 in
theorem callerFinalConstants {base : Word} (call : Invocation base) (i : Fin 80) :
    (callerFinalizeStarted call.view call.message).mem.read64 (base + 1552#64 + BitVec.ofNat 64 (8 * i.val)) =
      roundConstant i := by
  rw [← (callerCompressorMemory call).constants i]
  apply read64_eq_of_cells
  intro j
  let p := base + 1552#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have image : call.memory.image.Contains p := by
    unfold p
    rw [BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 1552 = 1552#64 from rfl, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.caller.memory.imageValid _ (by
      change 1552 + (8 * i.val + j.val) < 2256
      have := i.isLt
      have := j.isLt
      omega)
  have outside := call.caller.memory.frame_outside (.inr (.inr image))
  refine (finalStarted_keepsCell call p ?_).trans (callerUpdateBodyOutside call p outside)
  rw [(callerFinalizeSite call).entryStack, BitVec.sub_sub, show 304#64 + 96#64 = 400#64 from rfl,
    offsetFrame _ 400#64 640#64 rfl]
  exact frameOffset p _ 640 1040 96 (by decide) (by decide) outside

end Crypto.SHA512OneShot.ARM64
