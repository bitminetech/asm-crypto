import Proofs.SHA512OneShot.X86CallerUpdate
import Proofs.Ed25519PublicKey.X86SHAUpdateCount

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64 (wrapperUpdateEntry updateSaved updateDescriptor updateSkippedPartial
  updateNoPartialCode updateDescriptor_effect updateCountWord updateLengthWord updateOffsetWord
  updateNoPartial_effect)
open Crypto.X86_64 (byteView_read64 read64_write64)
open Crypto.Poly1305.X86_64 (caller_enter_execution enteredCaller entered_caller_state callerStack)
open Crypto.Ed25519.PublicKey.X86_64 (updateDescriptor_memory updateSave_regs seedWrapper_updateSavedCount)

structure UpdateFrontView (base : Val) (s : Cpu) (m : ByteList) : Prop where
  pc : (updateSkippedPartial (wrapperUpdateEntry s)).rip = base + 302#64
  live : (updateSkippedPartial (wrapperUpdateEntry s)).ms = none
  stack : (updateSkippedPartial (wrapperUpdateEntry s)).regs.get .rsp = s.regs.get .rsp - 328#64
  context : (updateSkippedPartial (wrapperUpdateEntry s)).regs.get .rbx = s.regs.get .rsp - 264#64
  source : (updateSkippedPartial (wrapperUpdateEntry s)).regs.get .rbp = s.regs.get .rdi + BitVec.ofNat 64 m.offset
  length : (updateSkippedPartial (wrapperUpdateEntry s)).regs.get .r12 = BitVec.ofNat 64 m.bytes.size
  memory : (updateSkippedPartial (wrapperUpdateEntry s)).mem =
    (updateSaved (wrapperUpdateEntry s)).mem.writeSize .q (s.regs.get .rsp - 264#64 + 64#64)
      (BitVec.ofNat 64 m.bytes.size)

private theorem skip_keepsMemory (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 79#64) = true) :
    (run updateNoPartialCode s).mem = s.mem := by
  change (step ⟨.jcc .e 74#64, 2⟩ (step ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩ s)).mem = s.mem
  rw [step_test_reg_reg .q .r13 .r13 live,
    step_jcc _ _ (by exact live) (fun _ => by simpa only [BitVec.add_assoc] using target)]

set_option maxRecDepth 8192 in
theorem callerUpdateFront {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : UpdateFrontView base s m := by
  let entry := wrapperUpdateEntry s
  let saved := updateSaved entry
  let desc := updateDescriptor entry
  let front := updateSkippedPartial entry
  have wrapper := callerUpdateEntry call
  have ready := updateSave_regs wrapper.live
  have before : saved = enteredCaller entry 8#64 4 := caller_enter_execution entry 8#64 4 wrapper.live
  have save := entered_caller_state entry 8#64 4
  have savedLive : saved.ms = none := by rw [before, save.1]; exact wrapper.live
  have savedPC : saved.rip = base + 190#64 := by rw [before, save.2.1, wrapper.pc, BitVec.add_assoc]; rfl
  have savedSP : saved.regs.get .rsp = s.regs.get .rsp - 328#64 := by
    rw [before, save.2.2.1, Regs.get_set_same, callerStack, wrapper.stack, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have bytes := callerUpdateSaved_encoding call
  have offset : updateOffsetWord saved = BitVec.ofNat 64 m.offset := by
    rw [updateOffsetWord, byteView_read64]
    exact bytes.offset
  have length : updateLengthWord saved = BitVec.ofNat 64 m.bytes.size := by
    rw [updateLengthWord, byteView_read64]
    exact bytes.count
  have zero := seedWrapper_updateSavedCount wrapper
  have d := updateDescriptor_effect saved savedLive
  have descPC : desc.rip = base + 223#64 := by rw [show desc.rip = _ from d.pc, savedPC, BitVec.add_assoc]; rfl
  have jump : canonical (desc.rip + 79#64) = true := by
    have target := (codeAuthority call Crypto.SHA512SeedImage.X86_64.update 176 (by decide +kernel)).code 126 (by decide +kernel)
    rw [descPC, BitVec.add_assoc]
    exact (show canonical (base + 302#64) = true from by simpa only [BitVec.add_assoc] using target.1)
  have noPartial := updateNoPartial_effect desc d.live (by rw [show desc.regs.get .r13 = _ from d.count, zero]; rfl) jump
  have memory := updateDescriptor_memory saved savedLive
  refine ⟨?_, noPartial.live, noPartial.stack.trans (d.stack.trans savedSP),
    noPartial.state.trans (d.state.trans (ready.1.trans wrapper.ctx)), ?_, noPartial.length.trans (d.length.trans length), ?_⟩
  · rw [show front.rip = _ from noPartial.pc, descPC, BitVec.add_assoc]
    rfl
  · rw [show front.regs.get .rbp = _ from noPartial.source, show desc.regs.get .rbp = _ from d.source,
      ready.2, wrapper.descriptor, offset]
  · rw [show front.mem = _ from skip_keepsMemory desc d.live jump, show desc.mem = _ from memory,
      zero, length, BitVec.zero_add, ready.1, wrapper.ctx]

end Crypto.SHA512OneShot.X86_64
