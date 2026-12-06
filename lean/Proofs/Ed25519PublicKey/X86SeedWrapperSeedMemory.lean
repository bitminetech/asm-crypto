import Proofs.Ed25519PublicKey.X86SeedWrapperUpdateData

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (byteView byteView_read)
open Crypto.HMACSHA256.X86_64 (enteredFrame frame_saved_memory frame_saved_outside savedBase store64_outside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (read8_of_cell address_delta)

theorem frameDistance (base : Val) (offset width : Nat) (small : width + offset < 2^64) :
    (base + BitVec.ofNat 64 offset - (base - BitVec.ofNat 64 width)).toNat = width + offset := by
  have eq : base + BitVec.ofNat 64 offset - (base - BitVec.ofNat 64 width) =
      BitVec.ofNat 64 (width + offset) := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 width), BitVec.add_assoc,
      BitVec.add_comm (BitVec.ofNat 64 width), BitVec.sub_add_cancel, BitVec.add_comm]
  rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem seedWrapperUpdate_keepsPayload {s : Cpu} {base : Val} {auth : Authority}
    (memory : SeedWrapperInitMemory base auth s) (initRef : SeedInitReferenceRead base s)
    (entry : WrapperUpdateEntryView base s) (n : Nat) (fit : n < 64) :
    let p := s.regs.get .rsp + BitVec.ofNat 64 n
    (wrapperUpdateEntry s).mem.read p = s.mem.read p := by
  let p := s.regs.get .rsp + BitVec.ofNat 64 n
  let initial := wrapperInitEntry s
  change (wrapperUpdateEntry s).mem.read p = s.mem.read p
  have init := seedWrapper_initializedView memory initRef
  have site := wrapperInitSite_view memory
  have placement := seedWrapperInit_placement memory
  obtain ⟨link, write⟩ := entry.memory
  have stack n' (safe : n' + n < 2^64) :
      (p - (s.regs.get .rsp - BitVec.ofNat 64 n')).toNat = n' + n :=
    frameDistance _ _ _ safe
  have callerKeep : (wrapperInitSite s).mem.read p = s.mem.read p := by
    rw [wrapperInitSite_memory s memory.live, ← frame_saved_memory .entry s]
    exact frame_saved_outside .entry s p (by rw [savedBase, stack 48 (by omega)]; omega)
  have initialKeep : initial.mem.read p = (wrapperInitSite s).mem.read p := by
    have effect : initial.mem = (wrapperInitSite s).mem.writeSize .q
        (s.regs.get .rsp - 272#64) ((wrapperInitSite s).rip + 5#64) := by
      have call := (call_operands _ _ site.live placement.call.canonical).2.2.2.2.2
      change (step (seedCall 49#64) (wrapperInitSite s)).mem = _
      rw [call, site.sp, BitVec.sub_sub]
      rfl
    rw [effect]
    exact store64_outside _ _ _ p (by rw [stack 272 (by omega)]; omega)
  have initKeep : (wrapperInitialized s).mem.read p = initial.mem.read p := by
    rw [← byteView_read, ← byteView_read initial.mem, init.memory]
    apply read8_of_cell
    apply writeWords_outside
    rw [stack 264 (by omega)]
    omega
  rw [write, store64_outside _ _ _ p (by rw [stack 272 (by omega)]; omega)]
  exact initKeep.trans (initialKeep.trans callerKeep)

private theorem savedPushBase {s : Cpu} {base : Val} (entry : WrapperUpdateEntryView base s) :
    savedBase (wrapperUpdateEntry s) = s.regs.get .rsp - 320#64 := by
  rw [savedBase, entry.stack, BitVec.sub_sub]
  rfl

set_option maxRecDepth 8192 in
theorem seedWrapper_updateSavedPayload {s : Cpu} {base : Val} {auth : Authority}
    (memory : SeedWrapperInitMemory base auth s) (initRef : SeedInitReferenceRead base s)
    (entry : WrapperUpdateEntryView base s) (n : Nat) (fit : n < 64) :
    let p := s.regs.get .rsp + BitVec.ofNat 64 n
    (updateSaved (wrapperUpdateEntry s)).mem.read p = s.mem.read p := by
  let p := s.regs.get .rsp + BitVec.ofNat 64 n
  have away : 48 ≤ (p - savedBase (wrapperUpdateEntry s)).toNat := by
    rw [savedPushBase entry, frameDistance _ n 320 (by omega)]
    omega
  exact (updateSave_read entry.live p away).trans (seedWrapperUpdate_keepsPayload memory initRef entry n fit)

set_option maxRecDepth 8192 in
private theorem payloadWord {s : Cpu} {base : Val} {auth : Authority}
    (memory : SeedWrapperInitMemory base auth s) (initRef : SeedInitReferenceRead base s)
    (entry : WrapperUpdateEntryView base s) (desc : s.regs.get .rdi = s.regs.get .rsp + 8#64)
    (offset : Nat) (fit : offset ≤ 48) :
    (updateSaved (wrapperUpdateEntry s)).mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 offset) =
      s.mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 offset) := by
  rw [desc]
  apply Mem.readN_congr
  intro j hj
  rw [BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact seedWrapper_updateSavedPayload memory initRef entry (8 + (offset + j)) (by change j < 8 at hj; omega)

set_option maxRecDepth 8192 in
theorem seedWrapper_updateData {s : Cpu} {base : Val} {auth : Authority}
    (memory : SeedWrapperInitMemory base auth s) (initRef : SeedInitReferenceRead base s)
    (entry : WrapperUpdateEntryView base s) (descriptor : s.regs.get .rdi = s.regs.get .rsp + 8#64)
    (length : s.mem.readSize .q (s.regs.get .rdi + 16#64) = 32#64)
    (offset : s.mem.readSize .q (s.regs.get .rdi + 8#64) = 24#64)
    (pc126 : canonical ((wrapperUpdateEntry s).rip + 126#64) = true)
    (pc156 : canonical ((wrapperUpdateEntry s).rip + 156#64) = true)
    (pc167 : canonical ((wrapperUpdateEntry s).rip + 167#64) = true)
    (pc189 : canonical ((wrapperUpdateEntry s).rip + 189#64) = true) :
    SeedUpdateData (wrapperUpdateEntry s) ∧ updateOffsetWord (updateSaved (wrapperUpdateEntry s)) = 24#64 := by
  have regs := updateSave_regs entry.live
  have word8 : updateOffsetWord (updateSaved (wrapperUpdateEntry s)) = 24#64 := by
    rw [updateOffsetWord, regs.2, entry.descriptor]
    exact (payloadWord memory initRef entry descriptor 8 (by decide)).trans offset
  have word16 : updateLengthWord (updateSaved (wrapperUpdateEntry s)) = 32#64 := by
    rw [updateLengthWord, regs.2, entry.descriptor]
    exact (payloadWord memory initRef entry descriptor 16 (by decide)).trans length
  refine ⟨⟨entry.live, seedWrapper_updateSavedCount entry, word16, pc126, pc156, pc167, pc189, ?_⟩, word8⟩
  intro j
  rw [word8, entry.ctx, entry.descriptor, descriptor]
  let sp := s.regs.get .rsp
  change 32 ≤ (sp + 8#64 + 24#64 + BitVec.ofNat 64 j.val - (sp - 264#64 + 72#64)).toNat
  have src : sp + 8#64 + 24#64 + BitVec.ofNat 64 j.val = sp + BitVec.ofNat 64 (32 + j.val) := by
    rw [BitVec.add_assoc sp, BitVec.add_assoc sp]
    exact congrArg (fun p : Val => sp + p) (by rw [← show BitVec.ofNat 64 32 = 8#64 + 24#64 from rfl, ← BitVec.ofNat_add])
  have dst : sp - 264#64 + 72#64 = sp - 192#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [src, dst, frameDistance sp (32 + j.val) 192 (by have := j.isLt; omega)]
  omega

end Crypto.Ed25519.PublicKey.X86_64
