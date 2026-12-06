import Proofs.Ed25519PublicKey.X86PublicKeyReference
import Proofs.Ed25519PublicKey.X86PointFieldEffect

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (step_mov)
open Crypto.HMACSHA256.X86_64 (direct_call)
open Crypto.SHA512Block.X86_64 (seedCall)

theorem parentExpandArgs (s : Cpu) (live : s.ms = none) :
    let ready := run publicKeyExpandArgs s
    ready.regs.get .rdi = s.regs.get .rsp ∧ ready.regs.get .rsi = s.regs.get .rdi ∧
      ready.regs.get .rbx = s.regs.get .rsi ∧ ready.regs.get .rsp = s.regs.get .rsp ∧ ready.mem = s.mem := by
  simp (config := {decide := true}) [run, publicKeyExpandArgs, step_mov, step_lea, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Value.writeView_q, Value.trunc_q, Ea.addr, Ea.offset, Regs.get_set_ne, Regs.get_set_same]

theorem parentMultiplyArgs (s : Cpu) (live : s.ms = none) :
    let ready := run publicKeyMultiplyArgs s
    ready.regs.get .rdi = s.regs.get .rsp + 64#64 ∧ ready.regs.get .rsi = s.regs.get .rsp ∧
      ready.regs.get .rdx = s.rip + 7320#64 ∧ ready.regs.get .rbx = s.regs.get .rbx ∧
      ready.regs.get .rsp = s.regs.get .rsp ∧ ready.mem = s.mem := by
  simp only [publicKeyMultiplyArgs, run, List.foldl_cons, List.foldl_nil]
  rw [step_lea .q .rdi _ live rfl]
  rw [step_lea .q .rsi _ (by exact live) rfl]
  rw [step_lea .q .rdx _ (by exact live) rfl]
  simp (config := {decide := true}) [Value.writeView_q, Ea.offset, Regs.get_set_ne,
    Regs.get_set_same, BitVec.add_assoc]

theorem parentEncodeArgs (s : Cpu) (live : s.ms = none) :
    let ready := run publicKeyEncodeArgs s
    ready.regs.get .rdi = s.regs.get .rbx ∧ ready.regs.get .rsi = s.regs.get .rsp + 64#64 ∧
      ready.regs.get .rsp = s.regs.get .rsp ∧ ready.mem = s.mem := by
  simp (config := {decide := true}) [run, publicKeyEncodeArgs, step_mov, step_lea, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Value.writeView_q, Value.trunc_q, Ea.addr, Ea.offset, Regs.get_set_ne, Regs.get_set_same]

theorem call_operands (s : Cpu) (disp : Val) (live : s.ms = none)
    (canon : canonical (s.rip + 5#64 + disp) = true) :
    let called := step (seedCall disp) s
    called.regs.get .rdi = s.regs.get .rdi ∧ called.regs.get .rsi = s.regs.get .rsi ∧
    called.regs.get .rdx = s.regs.get .rdx ∧ called.regs.get .rbx = s.regs.get .rbx ∧
    called.regs.get .rsp = s.regs.get .rsp - 8#64 ∧ called.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64) := by
  rw [show step (seedCall disp) s = _ from direct_call s disp live canon]
  simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem,
    Regs.get_set_same, Regs.get_set_ne]

attribute [local irreducible] publicExpanded publicMultiplied run

set_option maxRecDepth 8192 in
theorem publicKeyExpand_arguments {windows base authority s} (path : PublicKeyPlacement windows base authority s)
    (running : (publicSaved s).ms = none) :
    let called := publicExpandEntry s
    let parent := publicSaved s
    called.regs.get .rdi = parent.regs.get .rsp ∧ called.regs.get .rsi = parent.regs.get .rdi ∧
      called.regs.get .rbx = parent.regs.get .rsi ∧ called.regs.get .rsp = parent.regs.get .rsp - 8#64 := by
  have before := parentExpandArgs (publicSaved s) running
  have call := call_operands (publicExpandReady s) publicExpandDisplacement path.expandCall.live path.expandCall.canonical
  exact ⟨call.1.trans before.1, call.2.1.trans before.2.1, call.2.2.2.1.trans before.2.2.1,
    call.2.2.2.2.1.trans (congrArg (· - 8#64) before.2.2.2.1)⟩

set_option maxRecDepth 8192 in
theorem publicKeyMultiply_arguments {windows base authority s} (path : PublicKeyPlacement windows base authority s)
    (running : (publicExpanded windows s).ms = none) :
    let called := publicMultiplyEntry windows s
    let parent := publicExpanded windows s
    called.regs.get .rdi = parent.regs.get .rsp + 64#64 ∧ called.regs.get .rsi = parent.regs.get .rsp ∧
      called.regs.get .rdx = parent.rip + 7320#64 ∧ called.regs.get .rbx = parent.regs.get .rbx ∧
      called.regs.get .rsp = parent.regs.get .rsp - 8#64 := by
  have before := parentMultiplyArgs (publicExpanded windows s) running
  have call := call_operands (publicMultiplyReady windows s) publicMultiplyDisplacement path.multiplyCall.live path.multiplyCall.canonical
  exact ⟨call.1.trans before.1, call.2.1.trans before.2.1, call.2.2.1.trans before.2.2.1,
    call.2.2.2.1.trans before.2.2.2.1, call.2.2.2.2.1.trans (congrArg (· - 8#64) before.2.2.2.2.1)⟩

set_option maxRecDepth 8192 in
theorem publicKeyEncode_arguments {windows base authority s} (path : PublicKeyPlacement windows base authority s)
    (running : (publicMultiplied windows s).ms = none) :
    let called := publicEncodeEntry windows s
    let parent := publicMultiplied windows s
    called.regs.get .rdi = parent.regs.get .rbx ∧ called.regs.get .rsi = parent.regs.get .rsp + 64#64 ∧
      called.regs.get .rsp = parent.regs.get .rsp - 8#64 ∧
      called.mem = parent.mem.writeSize .q (parent.regs.get .rsp - 8#64) ((publicEncodeReady windows s).rip + 5#64) := by
  have before := parentEncodeArgs (publicMultiplied windows s) running
  have call := call_operands (publicEncodeReady windows s) publicEncodeDisplacement path.encodeCall.live path.encodeCall.canonical
  refine ⟨call.1.trans before.1, call.2.1.trans before.2.1,
    call.2.2.2.2.1.trans (congrArg (· - 8#64) before.2.2.1), ?_⟩
  have written := call.2.2.2.2.2
  rw [show (publicEncodeReady windows s).mem = _ from before.2.2.2,
    show (publicEncodeReady windows s).regs.get .rsp = _ from before.2.2.1] at written
  exact written

end Crypto.Ed25519.PublicKey.X86_64
