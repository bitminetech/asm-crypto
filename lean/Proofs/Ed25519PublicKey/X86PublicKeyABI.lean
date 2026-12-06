import Proofs.Ed25519PublicKey.X86PublicKeyExecution

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState return_run restored_stack_and_link restored_register restored_status restored_live)

def publicKeyReadyReturn (windows : Bool) (base : Val) (s : Cpu) :=
  step ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩ (publicEncoded windows base s)

private theorem zero_status (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩ s =
      {s with regs := s.regs.set .rax 0#64, rip := s.rip + 5#64} := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Value.trunc, Value.writeView, Size.mask]

structure PublicKeySavedFrame (s ready : Cpu) : Prop where
  live : ready.ms = none
  stack : ready.regs.get .rsp = s.regs.get .rsp - 248#64
  link : ready.mem.readSize .q (ready.regs.get .rsp + 248#64) = s.mem.readSize .q (s.regs.get .rsp)
  canonicalLink : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  regs : ∀ i : Fin 6, ready.mem.readSize .q (ready.regs.get .rsp + 200#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
    s.regs.get (savedReg i)

structure PublicKeyABI (s out : Cpu) : Prop where
  rsp : out.regs.get .rsp = s.regs.get .rsp + 8#64
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  regs : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  status : out.regs.get .rax = 0#64
  live : out.ms = none

private theorem returnABI (s ready : Cpu) (frame : PublicKeySavedFrame s ready) (zero : ready.regs.get .rax = 0#64) :
    PublicKeyABI s (restoredState ready 200#64 7) := by
  have native := restored_stack_and_link ready 200#64 7
  refine ⟨?_, ?_, fun i => (restored_register ready 200#64 7 i).trans (frame.regs i),
    (restored_status ready 200#64 7).trans zero, (restored_live ready 200#64 7).trans frame.live⟩
  · rw [native.1, frame.stack, BitVec.add_assoc]
    change s.regs.get .rsp - 248#64 + 256#64 = _
    rw [show 256#64 = 248#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · rw [native.2.1, BitVec.add_assoc]
    exact frame.link

def markPublicKeyResult (s : Cpu) := step ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩ s

private theorem epilogueABI (s encoded : Cpu) (live : encoded.ms = none)
    (frame : PublicKeySavedFrame s (markPublicKeyResult encoded)) :
    PublicKeyABI s (run publicKeyRestore encoded) ∧ (run publicKeyRestore encoded).mem = encoded.mem := by
  let ready := markPublicKeyResult encoded
  have step := zero_status encoded live
  have zero : ready.regs.get .rax = 0#64 := by
    unfold ready markPublicKeyResult
    rw [step, Regs.get_set_same]
  have same : ready.mem = encoded.mem := by
    unfold ready markPublicKeyResult
    rw [step]
  have target : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 200#64 + 48#64)) = true := by
    rw [BitVec.add_assoc]
    exact frame.link.symm ▸ frame.canonicalLink
  have returnShape : run publicKeyRestore encoded = restoredState ready 200#64 7 := by
    change run (returnCode 200#64 7) ready = _
    exact return_run ready 200#64 7 frame.live target
  rw [returnShape]
  exact ⟨returnABI s ready frame zero, (restored_stack_and_link ready 200#64 7).2.2.trans same⟩

attribute [local irreducible] publicEncoded run

set_option maxRecDepth 8192 in
theorem publicKeyReturned_abi (windows : Bool) (base : Val) (s : Cpu)
    (live : (publicEncoded windows base s).ms = none)
    (frame : PublicKeySavedFrame s (publicKeyReadyReturn windows base s)) :
    PublicKeyABI s (publicKeyReturned windows base s) ∧
      (publicKeyReturned windows base s).mem = (publicEncoded windows base s).mem :=
  epilogueABI s (publicEncoded windows base s) live frame

end Crypto.Ed25519.PublicKey.X86_64
