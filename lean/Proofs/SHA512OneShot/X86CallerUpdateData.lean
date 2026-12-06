import Proofs.SHA512OneShot.X86CallerBlocks
import Proofs.SHA512OneShot.X86UpdateABI
import Proofs.SHA512OneShot.TailAddress

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 8192 in
theorem callerUpdateData {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    UpdateDataInput (callerBlockFront s) (messageBlocks m.bytes.data) := by
  let t := callerBlockFront s
  let root := (callMemory base s extent).frame.base
  let blocks := messageBlocks m.bytes.data
  have native := callerUpdateFront call
  have length : (t.regs.get .r12).toNat % 128 = m.bytes.size % 128 := by
    rw [show t.regs.get .r12 = _ from native.length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.memory.countFits]
  have work : t.regs.get .rsp - 704#64 = root + 0#64 := by
    rw [show t.regs.get .rsp = _ from native.stack]
    change s.regs.get .rsp - 328#64 - 704#64 = s.regs.get .rsp - 1032#64 + 0#64
    rw [BitVec.sub_sub, BitVec.add_zero]
    rfl
  have hash : t.regs.get .rbx = root + 768#64 := by
    rw [show t.regs.get .rbx = _ from native.context]
    change s.regs.get .rsp - 264#64 = s.regs.get .rsp - 1032#64 + 768#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have buf : t.regs.get .rbx + 72#64 = root + 840#64 := by rw [hash, BitVec.add_assoc]; rfl
  have text (offset : Nat) (fits : offset < 2512) : canonical (base + BitVec.ofNat 64 offset) = true :=
    call.canonical _ (.inl (.inl (.inr (caller_region_contains_offset _ call.memory.imageValid _ fits))))
  refine ⟨callerUpdateBlocks call, ?_, ?_, ?_⟩
  · rw [show t.rip = _ from native.pc, BitVec.add_assoc]
    exact text 343 (by decide)
  · rw [show t.rip = _ from native.pc, BitVec.add_assoc]
    exact text 365 (by decide)
  · intro i
    let p := t.regs.get .rbp + (BitVec.ofNat 64 blocks.length <<< 7) + BitVec.ofNat 64 i.val
    have position : p = ((callMemory base s extent).payload m).base + BitVec.ofNat 64 (128 * blocks.length + i.val) := by
      unfold p
      rw [show t.regs.get .rbp = _ from native.source, fullBlockBytes m call.memory.countFits,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    have index : 128 * blocks.length + i.val < m.bytes.size :=
      tailInPayload m i.val (length ▸ i.isLt)
    have outside : 1032 ≤ (p - root).toNat := by
      apply call.memory.frame_outside
      left
      apply call.memory.payload_inside
      rw [position]
      exact caller_region_contains_offset _ call.memory.payload_valid _ index
    change (blocks ≠ [] → 704 ≤ (p - (t.regs.get .rsp - 704#64)).toNat) ∧
      64 ≤ (p - t.regs.get .rbx).toNat ∧ (t.regs.get .r12).toNat % 128 ≤ (p - (t.regs.get .rbx + 72#64)).toNat
    rw [work, buf, hash, length]
    refine ⟨fun _ => Crypto.SHA512OneShot.frameOffset _ _ 0 1032 704 (by decide) (by decide) outside,
      Crypto.SHA512OneShot.frameOffset _ _ 768 1032 64 (by decide) (by decide) outside,
      Crypto.SHA512OneShot.frameOffset _ _ 840 1032 _ (by decide) ?_ outside⟩
    have := Nat.mod_lt m.bytes.size (by decide : 0 < 128)
    omega

end Crypto.SHA512OneShot.X86_64
