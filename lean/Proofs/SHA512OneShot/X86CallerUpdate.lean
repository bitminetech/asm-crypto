import Proofs.SHA512OneShot.X86CallerInit
import Proofs.Ed25519PublicKey.X86SeedWrapperUpdateData

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_outside savedBase store64_outside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.SHA512Block.X86_64 (wrapperImage wrapperInitSite wrapperInitEntry wrapperInitialized wrapperUpdateEntry updateSaved seedCall)
open Crypto.Ed25519.PublicKey.X86_64 (wrapperInitSite_view wrapperInitSite_memory WrapperUpdateEntryView
  seedWrapperUpdate_entryView call_operands seedWrapper_updateSavedCount updateSave_read updateSave_regs)

private theorem frameAddress (s : Cpu) (n : Nat) (fits : n ≤ 1032) :
    s.regs.get .rsp - BitVec.ofNat 64 n = s.regs.get .rsp - 1032#64 + BitVec.ofNat 64 (1032 - n) := by
  have h : (1032#64 : Val) = BitVec.ofNat 64 n + BitVec.ofNat 64 (1032 - n) := by
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le fits]
  rw [h, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem callerUpdateEntry {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : WrapperUpdateEntryView base s := by
  have target := (codeAuthority call Crypto.SHA512SeedImage.X86_64.update 176 (by decide +kernel)).code 0 (by decide +kernel)
  exact seedWrapperUpdate_entryView (callerInitMemory call) (callerInitData call) (by simpa using target.1)

set_option maxRecDepth 8192 in
theorem callerUpdateSaved_keepsSetup {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (p : Val)
    (away272 : 8 ≤ (p - (s.regs.get .rsp - 272#64)).toNat)
    (away264 : 72 ≤ (p - (s.regs.get .rsp - 264#64)).toNat)
    (away320 : 48 ≤ (p - (s.regs.get .rsp - 320#64)).toNat) :
    (updateSaved (wrapperUpdateEntry s)).mem.read p = (wrapperInitSite s).mem.read p := by
  let entered := wrapperUpdateEntry s
  let initial := wrapperInitEntry s
  have site := wrapperInitSite_view (callerInitMemory call)
  have placement := callerInitPlacement call
  have init := callerInitialized call
  have entry := callerUpdateEntry call
  obtain ⟨_, write⟩ := entry.memory
  have saved : 48 ≤ (p - savedBase entered).toNat := by
    rw [savedBase, show entered.regs.get .rsp = _ from entry.stack, BitVec.sub_sub]
    exact away320
  have launch : initial.mem.read p = (wrapperInitSite s).mem.read p := by
    have changed := (call_operands (wrapperInitSite s) 49#64 site.live placement.call.canonical).2.2.2.2.2
    rw [show initial.mem = _ from changed, site.sp, BitVec.sub_sub, show 264#64 + 8#64 = 272#64 from rfl]
    exact store64_outside _ _ _ p away272
  have initialized : (wrapperInitialized s).mem.read p = initial.mem.read p := by
    rw [← byteView_read, ← byteView_read initial.mem, init.memory]
    exact read8_of_cell _ (writeWords_outside _ _ _ 9 p away264)
  have argument : entered.mem.read p = (wrapperInitialized s).mem.read p := by
    rw [show entered.mem = _ from write]
    exact store64_outside _ _ _ p away272
  exact (updateSave_read entry.live p saved).trans (argument.trans (initialized.trans launch))

theorem callerUpdateSaved_outside {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (p : Val)
    (outside : 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat) :
    (updateSaved (wrapperUpdateEntry s)).mem.read p = s.mem.read p := by
  let root := s.regs.get .rsp - 1032#64
  have away (n width : Nat) (nFits : n ≤ 1032) (widthFits : width ≤ n) :
      width ≤ (p - (s.regs.get .rsp - BitVec.ofNat 64 n)).toNat := by
    rw [frameAddress s n nFits]
    exact frameOffset p root (1032 - n) 1032 width (by omega) (by omega) outside
  refine (callerUpdateSaved_keepsSetup call p (away 272 8 (by decide) (by decide))
    (away 264 72 (by decide) (by decide)) (away 320 48 (by decide) (by decide))).trans ?_
  rw [wrapperInitSite_memory s call.running, ← frame_saved_memory .entry s]
  exact frame_saved_outside .entry s p (away 48 48 (by decide) (by decide))

theorem callerUpdateSaved_encoding {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    let opened := updateSaved (wrapperUpdateEntry s)
    EncodedByteList (byteView opened.mem) (opened.regs.get .rsi) m := by
  let opened := updateSaved (wrapperUpdateEntry s)
  have entry := callerUpdateEntry call
  have regs := updateSave_regs entry.live
  change EncodedByteList (byteView opened.mem) (opened.regs.get .rsi) m
  rw [show opened.regs.get .rsi = _ from regs.2, entry.descriptor]
  refine call.input.preserved call.memory.layout call.memory.extent call.memory.inputValid ?_
  intro p h
  have stable := callerUpdateSaved_outside call p (call.memory.frame_outside (.inl h))
  simpa only [byteView, Arm64.Memory.ofFn] using congrArg (fun b => some (none, b)) stable

end Crypto.SHA512OneShot.X86_64
