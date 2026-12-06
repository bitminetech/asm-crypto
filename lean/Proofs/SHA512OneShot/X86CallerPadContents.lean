import Proofs.SHA512OneShot.X86CallerFinalData
import Proofs.SHA512OneShot.PaddingOctets

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.SHA512Block.X86_64 (updateSaved wrapperUpdateEntry)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.HMACSHA256.X86_64 (store64_outside)

private theorem frameBased (stack width off : Val) (same : width + off = 1032#64) :
    stack - width = stack - 1032#64 + off := by rw [← same, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem callerUpdateFront_outside {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (p : Val)
    (outside : 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat) :
    (callerBlockFront s).mem.read p = s.mem.read p := by
  have place := callerUpdateFront call
  rw [show (callerBlockFront s).mem = _ from place.memory, store64_outside]
  · exact callerUpdateSaved_outside call p outside
  · rw [frameBased _ 264#64 768#64 rfl, BitVec.add_assoc, show 768#64 + 64#64 = BitVec.ofNat 64 832 from rfl]
    exact frameOffset p _ 832 1032 8 (by decide) (by decide) outside

theorem callerUpdateBody_outside {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (p : Val)
    (outside : 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat) :
    (callerUpdateBody s m).mem.read p = s.mem.read p := by
  let f := callerBlockFront s
  have front := callerUpdateFront call
  have body := updateBody_result f (messageBlocks m.bytes.data) (callerUpdateData call)
  have work : f.regs.get .rsp - 704#64 = s.regs.get .rsp - 1032#64 := by
    rw [show f.regs.get .rsp = _ from front.stack, BitVec.sub_sub]
    rfl
  have ctx : f.regs.get .rbx = s.regs.get .rsp - 1032#64 + 768#64 :=
    front.context.trans (frameBased _ 264#64 768#64 rfl)
  have buf : f.regs.get .rbx + 72#64 = s.regs.get .rsp - 1032#64 + 840#64 := by
    rw [ctx, BitVec.add_assoc]; rfl
  have stable : (callerUpdateBody s m).mem.read p = f.mem.read p :=
    body.outside p (fun _ => by rw [work]; exact (by decide : 704 ≤ 1032).trans outside)
      (by rw [ctx]; exact frameOffset p _ 768 1032 64 (by decide) (by decide) outside)
      (by
        rw [buf]
        have fits := Nat.mod_lt (f.regs.get .r12).toNat (by decide : 0 < 128)
        exact frameOffset p _ 840 1032 _ (by decide) (by omega) outside)
  exact stable.trans (callerUpdateFront_outside call p outside)

theorem callerFinalizeSaved_outside {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (p : Val)
    (outside : 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat) :
    (callerFinalizeSaved s m).mem.read p = s.mem.read p := by
  refine (finalSave_keeps call p ?_ ?_).trans (callerUpdateBody_outside call p outside)
  · rw [frameBased _ 272#64 760#64 rfl]
    exact frameOffset p _ 760 1032 8 (by decide) (by decide) outside
  · rw [frameBased _ 320#64 712#64 rfl]
    exact frameOffset p _ 712 1032 48 (by decide) (by decide) outside

set_option maxRecDepth 8192 in
theorem callerFinalizeTail {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (j : Nat) (inside : j < m.bytes.size % 128) :
    UInt8.ofBitVec ((callerFinalizeSaved s m).mem.read (s.regs.get .rsp - 264#64 + 72#64 + BitVec.ofNat 64 j)) =
      m.bytes.data[m.bytes.size / 128 * 128 + j]! := by
  let f := callerBlockFront s
  let blocks := messageBlocks m.bytes.data
  let addr := s.regs.get .rdi + BitVec.ofNat 64 m.offset
  have front := callerUpdateFront call
  have body := updateBody_result f blocks (callerUpdateData call)
  have nativeLen : (f.regs.get .r12).toNat % 128 = m.bytes.size % 128 := by
    rw [show f.regs.get .r12 = _ from front.length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.memory.countFits]
  let k : Fin ((f.regs.get .r12).toNat % 128) := ⟨j, nativeLen.symm ▸ inside⟩
  have fromBody := body.tail k
  have offset : j = k.val := rfl
  have addressed : f.regs.get .rbp + (BitVec.ofNat 64 blocks.length <<< 7) + BitVec.ofNat 64 k.val =
      addr + BitVec.ofNat 64 (128 * blocks.length + j) := by
    rw [show f.regs.get .rbp = addr from front.source, fullBlockBytes m call.memory.countFits, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← offset]
  have held : (callerBlockFront s).mem.read (addr + BitVec.ofNat 64 (128 * blocks.length + j)) =
      s.mem.read (addr + BitVec.ofNat 64 (128 * blocks.length + j)) := by
    apply callerUpdateFront_outside call
    apply call.memory.frame_outside
    left
    apply call.memory.payload_inside
    exact caller_region_contains_offset _ call.memory.payload_valid _ (tailInPayload m j inside)
  have tail := finalSave_contextByte call (72 + j) (by have := Nat.mod_lt m.bytes.size (by decide : 0 < 128); omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at tail
  rw [show f.regs.get .rbx = _ from front.context, addressed] at fromBody
  have actualByte : (callerUpdateBody s m).mem.read (s.regs.get .rsp - 264#64 + 72#64 + BitVec.ofNat 64 j) =
      (callerBlockFront s).mem.read (addr + BitVec.ofNat 64 (128 * blocks.length + j)) := fromBody
  rw [tail, actualByte, held]
  change UInt8.ofBitVec ((byteView s.mem).read8 (addr + BitVec.ofNat 64 (128 * blocks.length + j))) = _
  rw [show blocks.length = m.bytes.size / 128 from messageBlocks_length _, Nat.mul_comm 128 (m.bytes.size / 128),
    show addr = s.regs.get .rdi + BitVec.ofNat 64 m.offset from rfl,
    BitVec.add_assoc, ← BitVec.ofNat_add, call.input.bytes ⟨_, by
      have h := tailInPayload m j inside
      rw [messageBlocks_length, Nat.mul_comm 128] at h
      exact h⟩]
  have valid : m.bytes.size / 128 * 128 + j < m.bytes.size := by
    have fact := tailInPayload m j inside
    rw [messageBlocks_length, Nat.mul_comm 128] at fact
    exact fact
  change UInt8.ofBitVec (m.bytes[m.bytes.size / 128 * 128 + j]!.toBitVec) = _
  rw [UInt8.ofBitVec_toBitVec, getElem!_pos m.bytes _ valid, getElem!_pos m.bytes.data _ valid]
  rfl

end Crypto.SHA512OneShot.X86_64
