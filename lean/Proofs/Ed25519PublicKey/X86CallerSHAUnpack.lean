import Proofs.Ed25519PublicKey.X86SHAUnpackAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.Ed25519.PublicKey (CallerGeometry)

structure CallerSHAUnpack (windows : Bool) (base : Val) (auth : Authority) (s final : Cpu) : Prop where
  compressor : CallerSHACompressorEntry windows base auth s final
  openFrame : SHACompressorOpen (imageBase windows base .shaBlocks) auth (finalBlockEntry final)
  input : SHAUnpackMemory (imageBase windows base .shaBlocks) auth (blockPrepared (finalBlockEntry final))
  stack : (blockPrepared (finalBlockEntry final)).regs.get .rsp = s.regs.get .rsp - 1416#64
  source : (blockPrepared (finalBlockEntry final)).regs.get .rsi = s.regs.get .rsp - 576#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem publicKeySHA_unpackMemory {windows base auth s seed} (caller : CallerSHACompressorMemory windows base auth s)
    (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (stackWrite : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j))
    (stackRead : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j)) :
    CallerSHAUnpack windows base auth s (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) := by
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let final := wrapperFinalEntry sha
  let block := finalBlockEntry final
  let ready := blockPrepared block
  let start := imageBase windows base .shaBlocks
  let frame := s.regs.get .rsp - 1416#64
  have relative (off j : Nat) :
      frame + BitVec.ofNat 64 off + BitVec.ofNat 64 j = frame + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have buffer : s.regs.get .rsp - 576#64 = frame + 840#64 := by
    simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have pad (j : Nat) (_ : 32 ≤ j) (fit : j < 128) :
      canonical (s.regs.get .rsp - 576#64 + BitVec.ofNat 64 j) = true ∧
        auth.writable (s.regs.get .rsp - 576#64 + BitVec.ofNat 64 j) := by
    rw [buffer, relative 840 j]
    exact stackWrite _ (by omega)
  have entry := publicKeySHA_compressorEntry caller seedData geometry pad
  have saveAddr : block.regs.get .rsp - 48#64 = frame + 648#64 := by
    rw [show block.regs.get .rsp = _ from entry.stack, BitVec.sub_sub]
    simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have countAddr : block.regs.get .rsp - 56#64 = frame + 640#64 := by
    rw [show block.regs.get .rsp = _ from entry.stack, BitVec.sub_sub]
    simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have openMemory : SHACompressorOpenMemory start auth block := by
    refine ⟨entry.dispatch.pc.trans (wrapperOffsets windows base).2.2.2, entry.text, entry.code,
      entry.dispatch.live, entry.dispatch.blocks, ?_, ?_⟩
    · intro j fit
      rw [saveAddr, relative 648 j]
      exact stackWrite _ (by omega)
    · intro j fit
      rw [countAddr, relative 640 j]
      exact stackWrite _ (by omega)
  have openFrame := seedSHACompressorOpen_fromMemory openMemory
  have frameBase : ready.regs.get .rsp = frame := by
    rw [show ready.regs.get .rsp = _ from openFrame.ready.stack, callerStack, entry.stack,
      BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have shaStack : sha.regs.get .rsp = s.regs.get .rsp - 384#64 := by
    rw [show sha.regs.get .rsp = _ from seedData.data.stack,
      (publicKeyExpandEntry_fromMemory caller.final.copy.update.init.expand.top).stack, BitVec.sub_sub]
    rfl
  have dispatch := publicKeySHA_finalDispatch caller.final seedData geometry
  have input : ready.regs.get .rsi = s.regs.get .rsp - 576#64 := by
    rw [show ready.regs.get .rsi = _ from openFrame.ready.source, show block.regs.get .rsi = _ from entry.dispatch.buffer,
      show final.regs.get .rdi = _ from dispatch.place.ctx, shaStack, BitVec.sub_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have pc : ready.rip = start + 36#64 := by
    rw [show ready.rip = _ from openFrame.ready.pc, show block.rip = _ from openMemory.origin]
  have available : UnpackInput ready := by
    refine ⟨openFrame.ready.live, openFrame.ready.cursor, ?_, ?_⟩
    · rw [pc]
      exact (entry.code.code 36 (by decide +kernel)).1
    · intro i j
      rw [input, frameBase, buffer, wordOffset, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm frame,
        BitVec.add_sub_cancel]
      exact (show ∀ i : Fin 16, ∀ j : Fin 8,
        128 ≤ (840#64 + (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)).toNat by decide +kernel) i j
  refine ⟨entry, openFrame, ⟨pc, openFrame.text, entry.code, available, ?_, ?_⟩, frameBase, input⟩
  · intro j fit
    rw [input, buffer, relative 840 j]
    exact stackRead _ (by omega)
  · intro j fit
    rw [frameBase]
    exact stackWrite _ (by omega)

end Crypto.Ed25519.PublicKey.X86_64
