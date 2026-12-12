import Proofs.Ed25519Expand.X86DescriptorResult

namespace Crypto.Ed25519.Expand.X86_64

open X86 Crypto.Baseline Crypto.Ed25519.PublicKey.X86_64
open Crypto.SHA512Block.X86_64 (seedCall)
open Crypto.HMACSHA256.X86_64 (store64_outside savedBase pushedMemory direct_call)
open Crypto.ARM64.Imported (address_delta)

theorem call_operands (s : Cpu) (disp : Val) (live : s.ms = none)
    (canon : canonical (s.rip + 5#64 + disp) = true) :
    let called := step (seedCall disp) s
    called.regs.get .rdi = s.regs.get .rdi ∧ called.regs.get .rsi = s.regs.get .rsi ∧
    called.regs.get .rdx = s.regs.get .rdx ∧ called.regs.get .rbx = s.regs.get .rbx ∧
    called.regs.get .rsp = s.regs.get .rsp - 8#64 ∧ called.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64) := by
  rw [show step (seedCall disp) s = _ from direct_call s disp live canon]
  simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem,
    Regs.get_set_same, Regs.get_set_ne]

private theorem readyMemory (s : Cpu) (live : (expandPayload s).ms = none) :
    (expandCallSite s).mem = (expandPayload s).mem := by
  have keeps (u : Cpu) (running : u.ms = none) : (run expandHashArgs u).mem = u.mem := by
    simp [expandHashArgs, step, Cpu.stopped, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg]
  exact keeps _ live

private theorem pushedBelowDescriptor (sp : Val) (off : Nat) (fit : off < 56) :
    8 ≤ (sp - 120#64 + BitVec.ofNat 64 off - (sp - 128#64)).toNat := by
  have relative : sp - 120#64 = (sp - 128#64) + 8#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [relative, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 + off < 2^64 by omega)]
  omega

structure ExpandHashEntryData (windows : LinkProfile) (s : Cpu) : Prop where
  descriptor : (expandSHAEntry windows s).regs.get .rdi = s.regs.get .rsp - 120#64
  output : (expandSHAEntry windows s).regs.get .rsi = s.regs.get .rsi
  stack : (expandSHAEntry windows s).regs.get .rsp = s.regs.get .rsp - 128#64
  size : (expandSHAEntry windows s).mem.readSize .q ((expandSHAEntry windows s).regs.get .rdi) = 56#64
  offset : (expandSHAEntry windows s).mem.readSize .q ((expandSHAEntry windows s).regs.get .rdi + 8#64) = 24#64
  length : (expandSHAEntry windows s).mem.readSize .q ((expandSHAEntry windows s).regs.get .rdi + 16#64) = 32#64
  seed : ∀ j : Fin 32,
    (expandSHAEntry windows s).mem.read ((expandSHAEntry windows s).regs.get .rdi + 24#64 + BitVec.ofNat 64 j.val) =
      s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 j.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem expandHashEntry_data {windows base auth s} (p : ExpandPrefixPlacement windows base auth s)
    (ready : ExpandSeedSnapshot s) : ExpandHashEntryData windows s := by
  have before := expandPrefix_control s ready.live
  have called := call_operands (expandCallSite s) (hashOffset windows - 89#64) p.call.live p.call.canonical
  have descriptor : (expandSHAEntry windows s).regs.get .rdi = s.regs.get .rsp - 120#64 :=
    called.1.trans before.readyDescriptor
  have stack : (expandSHAEntry windows s).regs.get .rsp = s.regs.get .rsp - 128#64 := by
    have effect : (expandSHAEntry windows s).regs.get .rsp = _ := called.2.2.2.2.1
    rw [effect, before.readyStack, BitVec.sub_sub]
    rfl
  have memory : (expandSHAEntry windows s).mem =
      (expandPayload s).mem.writeSize .q (s.regs.get .rsp - 128#64) ((expandCallSite s).rip + 5#64) := by
    change (step (seedCall (hashOffset windows - 89#64)) (expandCallSite s)).mem = _
    rw [called.2.2.2.2.2, readyMemory s before.payloadLive, before.readyStack, BitVec.sub_sub]
    rfl
  have preserves (off : Nat) (fit : off < 56) :
      (expandSHAEntry windows s).mem.read (s.regs.get .rsp - 120#64 + BitVec.ofNat 64 off) =
        (expandPayload s).mem.read (s.regs.get .rsp - 120#64 + BitVec.ofNat 64 off) := by
    rw [memory]
    exact store64_outside _ _ _ _ (pushedBelowDescriptor _ off fit)
  have preservesWord (off : Nat) (fit : off + 8 ≤ 56) :
      (expandSHAEntry windows s).mem.readSize .q (s.regs.get .rsp - 120#64 + BitVec.ofNat 64 off) =
        (expandPayload s).mem.readSize .q (s.regs.get .rsp - 120#64 + BitVec.ofNat 64 off) := by
    apply Mem.readN_congr
    intro j hj
    change j < 8 at hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact preserves (off + j) (by omega)
  refine ⟨descriptor, called.2.1.trans before.readyDest, stack, ?_, ?_, ?_, ?_⟩
  · rw [descriptor]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      (preservesWord 0 (by decide)).trans (expandPayload_headerWords s ready.toExpandDescriptorRead ⟨0, by decide⟩)
  · rw [descriptor]
    exact (preservesWord 8 (by decide)).trans (expandPayload_headerWords s ready.toExpandDescriptorRead ⟨1, by decide⟩)
  · rw [descriptor]
    exact (preservesWord 16 (by decide)).trans (expandPayload_headerWords s ready.toExpandDescriptorRead ⟨2, by decide⟩)
  · intro j
    rw [descriptor, BitVec.add_assoc, ← show BitVec.ofNat 64 24 = 24#64 from rfl, ← BitVec.ofNat_add,
      preserves (24 + j.val) (by have := j.isLt; omega), BitVec.ofNat_add, ← BitVec.add_assoc]
    exact expandPayload_seedBytes s ready j


set_option maxRecDepth 8192 in
theorem expandHashEntry_keepsCallerCells {windows base auth s}
    (p : ExpandPrefixPlacement windows base auth s) (ready : ExpandDescriptorRead s) (j : Fin 304) :
    (expandSHAEntry windows s).mem.read (savedBase s + BitVec.ofNat 64 j.val) =
      (pushedMemory s 6).read (savedBase s + BitVec.ofNat 64 j.val) := by
  have before := expandPrefix_control s ready.live
  have called := call_operands (expandCallSite s) (hashOffset windows - 89#64) p.call.live p.call.canonical
  have memory : (expandSHAEntry windows s).mem =
      (expandPayload s).mem.writeSize .q (s.regs.get .rsp - 128#64) ((expandCallSite s).rip + 5#64) := by
    change (step (seedCall (hashOffset windows - 89#64)) (expandCallSite s)).mem = _
    rw [called.2.2.2.2.2, readyMemory s before.payloadLive, before.readyStack, BitVec.sub_sub]
    rfl
  rw [memory]
  refine (store64_outside _ _ _ _ ?_).trans (expandPayload_keepsCallerCells s ready j)
  have pos (sp : Val) : sp - 48#64 = sp - 128#64 + 80#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [savedBase, pos, BitVec.add_assoc, address_delta]
  exact (show ∀ i : Fin 304, 8 ≤ (80#64 + BitVec.ofNat 64 i.val).toNat by decide +kernel) j

theorem expandHashEntry_keepsSavedFrame {windows base auth s}
    (p : ExpandPrefixPlacement windows base auth s) (ready : ExpandDescriptorRead s) (j : Fin 56) :
    (expandSHAEntry windows s).mem.read (savedBase s + BitVec.ofNat 64 j.val) =
      (pushedMemory s 6).read (savedBase s + BitVec.ofNat 64 j.val) :=
  expandHashEntry_keepsCallerCells p ready ⟨j.val, by have := j.isLt; omega⟩

end Crypto.Ed25519.Expand.X86_64
