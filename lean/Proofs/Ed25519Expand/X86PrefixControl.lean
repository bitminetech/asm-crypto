import Proofs.Ed25519Expand.X86Observations
import Proofs.Ed25519PublicKey.X86SharedSHAFragment
import Proofs.Ed25519Expand.X86Stages

namespace Crypto.Ed25519.Expand.X86_64

open X86 Crypto.Baseline Crypto.Ed25519.PublicKey.X86_64
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state)
open Crypto.SHA512Block.X86_64 (SeedCallPlacement seedCall)
open Crypto.X86_64.FieldReplay (loaded)

structure ExpandPrefixControl (s : Cpu) : Prop where
  savedPC : (expandSaved s).rip = s.rip + 14#64
  savedStack : (expandSaved s).regs.get .rsp = s.regs.get .rsp - 120#64
  savedLive : (expandSaved s).ms = none
  savedSource : (expandSaved s).regs.get .rdi = s.regs.get .rdi
  headerPC : (expandHeader s).rip = s.rip + 43#64
  headerStack : (expandHeader s).regs.get .rsp = s.regs.get .rsp - 120#64
  headerSource : (expandHeader s).regs.get .rdi = s.regs.get .rdi
  headerLive : (expandHeader s).ms = none
  payloadPC : (expandPayload s).rip = s.rip + 78#64
  payloadLive : (expandPayload s).ms = none
  readyPC : (expandCallSite s).rip = s.rip + 84#64
  readyStack : (expandCallSite s).regs.get .rsp = s.regs.get .rsp - 120#64
  readyDest : (expandCallSite s).regs.get .rsi = s.regs.get .rsi
  readyDescriptor : (expandCallSite s).regs.get .rdi = s.regs.get .rsp - 120#64
  readyLive : (expandCallSite s).ms = none

private theorem header_control (s : Cpu) (live : s.ms = none) :
    let out := run expandDescriptorHeader s
    out.rip = s.rip + 29#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rbx = s.regs.get .rsi ∧ out.ms = none := by
  simp (config := {decide := true}) [expandDescriptorHeader, atBase, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem payload_control (s : Cpu) (live : s.ms = none) :
    let out := run expandDescriptorPayload s
    out.rip = s.rip + 35#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rbx = s.regs.get .rbx ∧ out.ms = none := by
  have code : expandDescriptorPayload = expandWord 0 ++ expandWord 1 ++ expandWord 2 ++ expandWord 3 := rfl
  rw [code]
  simp (config := {decide := true}) [expandWord, atBase, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc_q, Regs.get_set_ne, BitVec.add_assoc]

private theorem hashArgs_control (s : Cpu) (live : s.ms = none) :
    let out := run expandHashArgs s
    out.rip = s.rip + 6#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rsi = s.regs.get .rbx ∧ out.regs.get .rdi = s.regs.get .rsp ∧ out.ms = none := by
  simp (config := {decide := true}) [expandHashArgs, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView,
    Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem expandPrefix_control (s : Cpu) (live : s.ms = none) : ExpandPrefixControl s := by
  let saved := expandSaved s
  let header := expandHeader s
  let payload := expandPayload s
  let ready := expandCallSite s
  have savedEq : saved = Crypto.Poly1305.X86_64.enteredCaller s 72#64 4 := caller_enter_execution s 72#64 4 live
  have effect := entered_caller_state s 72#64 4
  have savedPc : saved.rip = s.rip + 14#64 := by rw [savedEq]; exact effect.2.1
  have savedStack : saved.regs.get .rsp = s.regs.get .rsp - 120#64 := by
    rw [savedEq, effect.2.2.1, Regs.get_set_same, Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub]
    rfl
  have savedLive : saved.ms = none := by rw [savedEq, effect.1]; exact live
  have savedSource : saved.regs.get .rdi = s.regs.get .rdi := by
    rw [savedEq, effect.2.2.1]
    exact Regs.get_set_ne _ _ _ _ (by decide)
  have savedTarget : saved.regs.get .rsi = s.regs.get .rsi := by
    rw [savedEq, effect.2.2.1]
    exact Regs.get_set_ne _ _ _ _ (by decide)
  have head := header_control saved savedLive
  have headPc : header.rip = s.rip + 43#64 := by
    change (run expandDescriptorHeader saved).rip = _
    rw [head.1, savedPc, BitVec.add_assoc]
    rfl
  have headStack : header.regs.get .rsp = s.regs.get .rsp - 120#64 := head.2.1.trans savedStack
  have headSource : header.regs.get .rdi = s.regs.get .rdi := head.2.2.1.trans savedSource
  have copy := payload_control header head.2.2.2.2
  have copyPc : payload.rip = s.rip + 78#64 := by
    change (run expandDescriptorPayload header).rip = _
    rw [copy.1, headPc, BitVec.add_assoc]
    rfl
  have copyStack : payload.regs.get .rsp = s.regs.get .rsp - 120#64 := copy.2.1.trans headStack
  have copyDest : payload.regs.get .rbx = s.regs.get .rsi := copy.2.2.1.trans (head.2.2.2.1.trans savedTarget)
  have args := hashArgs_control payload copy.2.2.2
  have argsPc : ready.rip = s.rip + 84#64 := by
    change (run expandHashArgs payload).rip = _
    rw [args.1, copyPc, BitVec.add_assoc]
    rfl
  exact ⟨savedPc, savedStack, savedLive, savedSource, headPc, headStack, headSource, head.2.2.2.2,
    copyPc, copy.2.2.2, argsPc, args.2.1.trans copyStack, args.2.2.1.trans copyDest,
    args.2.2.2.1.trans copyStack, args.2.2.2.2⟩

set_option maxRecDepth 8192 in
theorem expandPrefix_destinationHeld (s : Cpu) (live : s.ms = none) :
    (expandCallSite s).regs.get .rbx = s.regs.get .rsi := by
  let saved := expandSaved s
  let ready := expandHeader s
  let payload := expandPayload s
  have entered : saved = Crypto.Poly1305.X86_64.enteredCaller s 72#64 4 :=
    caller_enter_execution s 72#64 4 live
  have savedLive : saved.ms = none := (expandPrefix_control s live).savedLive
  have source : saved.regs.get .rsi = s.regs.get .rsi := by
    rw [show saved = _ from entered, (entered_caller_state s 72#64 4).2.2.1]
    exact Regs.get_set_ne _ _ _ _ (by decide)
  have first := header_control saved savedLive
  have second := payload_control ready first.2.2.2.2
  have args (s : Cpu) (live : s.ms = none) : (run expandHashArgs s).regs.get .rbx = s.regs.get .rbx := by
    simp (config := {decide := true}) [expandHashArgs, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q, Regs.get_set_ne]
  exact (args payload second.2.2.2).trans (second.2.2.1.trans (first.2.2.2.1.trans source))

end Crypto.Ed25519.Expand.X86_64
