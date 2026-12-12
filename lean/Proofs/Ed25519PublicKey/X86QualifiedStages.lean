import Proofs.Ed25519PublicKey.X86QualifiedLinkedMemory

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (step_mov)
open Crypto.SHA512Block.X86_64 (seedCall seedCallAccess SeedCallPlacement)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_valid stackRegion_slice)

private theorem multiplyData (auth : Authority) (s : Cpu) : observedDataGrants auth mulSetup s := by
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem encodeData (auth : Authority) (s : Cpu) : observedDataGrants auth encodeSetup s := by
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem multiplyControl (s : Cpu) (live : s.ms = none) :
    (execute mulSetup s).rip = s.rip + 16#64 ∧ (execute mulSetup s).ms = none := by
  simp only [mulSetup, execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea .q .rdi _ live rfl, step_lea .q .rsi _ (by exact live) rfl,
    step_lea .q .rdx _ (by exact live) rfl]
  simp [live, BitVec.add_assoc]

private theorem encodeControl (s : Cpu) (live : s.ms = none) :
    (execute encodeSetup s).rip = s.rip + 8#64 ∧ (execute encodeSetup s).ms = none := by
  simp (config := {decide := true}) [execute, encodeSetup, step_mov, step_lea, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Value.writeView_q, Value.trunc_q, Ea.addr, Ea.offset, BitVec.add_assoc]

def callSlot (s : Cpu) := regionSlice (rootFrame s) 1160 8

theorem callSlotBase {profile base root auth} (layout : Layout profile base root auth) :
    (callSlot root).base = root.regs.get .rsp - 256#64 := by
  unfold callSlot rootFrame
  rw [stackRegion_slice _ _ _ _ (by decide)]

theorem scheduledReturnWord {profile base root auth} {serial final : Cpu}
    (layout : Layout profile base root auth)
    (stack : serial.regs.get .rsp = root.regs.get .rsp - 256#64)
    (eqRegs : final.regs = serial.regs)
    (kept : KeepsBorrowed (scope profile base root) serial.mem.read final.mem.read) :
    final.mem.readSize .q (final.regs.get .rsp) = serial.mem.readSize .q (serial.regs.get .rsp) := by
  have valid := stackRegion_valid _ _ layout.stackSpace
  have inside (p : Val) (h : (callSlot root).Contains p) : (scope profile base root).protected p :=
    .inr (.inl (regionSlice_inside _ _ _ valid (by decide : 1160 + 8 ≤ 1416) p h))
  have word := readWordIn (callSlot root) (regionSlice_valid _ _ _ valid (by decide : 1160 + 8 ≤ 1416)) 0
    (by change 0 + 8 ≤ 8; decide) (fun p h => kept p (inside p h))
  rw [eqRegs, stack, ← callSlotBase layout]
  simpa only [BitVec.add_zero] using word

private theorem callMemory {profile base root auth before} {final : Cpu} {code : List Instr} {disp : Val}
    (layout : Layout profile base root auth)
    (live : (execute code before).ms = none)
    (target : canonical ((execute code before).rip + 5#64 + disp) = true)
    (stack : (execute code before).regs.get .rsp = root.regs.get .rsp - 248#64)
    (same : (execute code before).mem = before.mem)
    (kept : KeepsBorrowed (scope profile base root)
      (X86.step (seedCall disp) (execute code before)).mem.read final.mem.read) :
    ∀ p, (scope profile base root).protected p → 8 ≤ (p - (callSlot root).base).toNat →
      final.mem.read p = before.mem.read p := by
  intro p held away
  have moved := Crypto.HMACSHA256.X86_64.direct_call (execute code before) disp live target
  change step (seedCall disp) (execute code before) = _ at moved
  refine (kept p held).trans ?_
  rw [moved]
  change ((execute code before).mem.writeSize .q ((execute code before).regs.get .rsp - 8#64)
    ((execute code before).rip + 5#64)).read p = _
  rw [stack, BitVec.sub_sub, show (248#64 : Val) + 8#64 = 256#64 from rfl, ← callSlotBase layout, same]
  exact Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ away

def multiplyEvents (base sp : Val) : List Event :=
  [(base + 32#64, mulSetup[0]!, []), (base + 36#64, mulSetup[1]!, []),
    (base + 43#64, mulSetup[2]!, []), callEvent (base + 48#64) (sp - 248#64) (2640#64 - 53#64)]

def encodeEvents (base sp : Val) : List Event :=
  [(base + 53#64, encodeSetup[0]!, []), (base + 56#64, encodeSetup[1]!, []),
    callEvent (base + 61#64) (sp - 248#64) (4688#64 - 66#64)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem multiplyTrajectory {profile base root before auth} (layout : Layout profile base root auth)
    (text : WrapperText base before auth) (pc : before.rip = base + 32#64)
    (live : before.ms = none) (stack : before.regs.get .rsp = root.regs.get .rsp - 248#64)
    (target : canonical (mulBase base) = true) (env : Environment (scope profile base root)) (tick : Nat) :
    ∃ events entered, Scheduled profile base auth env tick before events entered ∧
      MultiplyABI base root entered ∧ entered.regs.get .rbx = before.regs.get .rbx ∧ events.length = 4 ∧ events = multiplyEvents base (root.regs.get .rsp) ∧
      (∀ p, (scope profile base root).protected p → 8 ≤ (p - (callSlot root).base).toNat →
        entered.mem.read p = before.mem.read p) := by
  have control := multiplyControl before live
  obtain ⟨first, path, count, trace⟩ := text.scalarReplay layout (off := 32) (code := mulSetup) pc
    (by decide +kernel) (multiplyData _ _) control.2
  let middle := execute mulSetup before
  have pos : middle.rip = base + BitVec.ofNat 64 48 := by
    rw [control.1, pc]
    bv_omega
  have sp : middle.regs.get .rsp = root.regs.get .rsp - 248#64 :=
    (multiplyArguments before live).2.2.2.1.trans stack
  have canonicalTarget : canonical (middle.rip + 5#64 + (2640#64 - 53#64)) = true := by
    have equality : middle.rip + 5#64 + (2640#64 - 53#64) = mulBase base := by rw [pos]; unfold mulBase; bv_omega
    rw [equality]
    exact target
  have ready := callPlacement layout (path.keepsCode layout text) (off := 48) (disp := 2640#64 - 53#64)
    (by decide) pos control.2 sp canonicalTarget
  have joined := path.append (CallerReplay.call ready (by decide) entry_decodes.2.2.2.2.1)
  obtain ⟨entered, run, wherePC, regs, running, kept⟩ := joined.runInCaller text env tick
  have binding := multiply_call_bindings live pc ready
  have actualStack : (X86.step (seedCall (2640#64 - 53#64)) middle).regs.get .rsp = root.regs.get .rsp - 256#64 := by
    rw [binding.2.2.2.2.2.1, stack, BitVec.sub_sub]
    rfl
  have observed : first ++ [(middle.rip, seedCall (2640#64 - 53#64), seedCallAccess middle)] =
      multiplyEvents base (root.regs.get .rsp) := by
    rw [trace, pos, seedCallAccess, sp]
    simp only [mulSetup, observeScalarCode]
    rw [step_lea .q .rdi _ live rfl, step_lea .q .rsi _ (by exact live) rfl]
    simp [multiplyEvents, mulSetup, callEvent, seedCallAccess, localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Cpu.setRip, Cpu.setReg, pc, BitVec.add_assoc]
  refine ⟨_, entered, run, ⟨wherePC.trans binding.1, running.trans binding.2.1,
    (congrArg (fun r => r.get .rdi) regs).trans (binding.2.2.1.trans stack),
    (congrArg (fun r => r.get .rsi) regs).trans binding.2.2.2.1,
    (congrArg (fun r => r.get .rdx) regs).trans (binding.2.2.2.2.1.trans (congrArg (· + 64#64) stack)),
    (congrArg (fun r => r.get .rsp) regs).trans actualStack,
    (scheduledReturnWord layout actualStack regs kept).trans binding.2.2.2.2.2.2⟩,
    ?_, by rw [List.length_append, count]; rfl, observed,
    callMemory layout control.2 canonicalTarget sp (multiplyArguments before live).2.2.2.2 kept⟩
  rw [regs]
  have moved := Crypto.HMACSHA256.X86_64.direct_call middle (2640#64 - 53#64) control.2 canonicalTarget
  change step (seedCall _) middle = _ at moved
  rw [moved]
  change ((middle.regs.set .rsp (middle.regs.get .rsp - 8#64)).get .rbx) = _
  rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbx)]
  unfold middle
  simp only [mulSetup, execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea .q .rdi _ live rfl, step_lea .q .rsi _ (by exact live) rfl,
    step_lea .q .rdx _ (by exact live) rfl]
  simp [Cpu.setReg, Regs.get_set_ne]


set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem encodeTrajectory {profile base root before auth} (layout : Layout profile base root auth)
    (text : WrapperText base before auth) (pc : before.rip = base + 53#64)
    (live : before.ms = none) (stack : before.regs.get .rsp = root.regs.get .rsp - 248#64)
    (result : before.regs.get .rbx = root.regs.get .rsi)
    (target : canonical (encodeBase base) = true) (env : Environment (scope profile base root)) (tick : Nat) :
    ∃ events entered, Scheduled profile base auth env tick before events entered ∧ EncodeABI base root entered ∧ events.length = 3 ∧ events = encodeEvents base (root.regs.get .rsp) ∧
      (∀ p, (scope profile base root).protected p → 8 ≤ (p - (callSlot root).base).toNat →
        entered.mem.read p = before.mem.read p) := by
  have control := encodeControl before live
  obtain ⟨first, path, count, trace⟩ := text.scalarReplay layout (off := 53) (code := encodeSetup) pc
    (by decide +kernel) (encodeData _ _) control.2
  let middle := execute encodeSetup before
  have pos : middle.rip = base + BitVec.ofNat 64 61 := by
    rw [control.1, pc]
    bv_omega
  have sp : middle.regs.get .rsp = root.regs.get .rsp - 248#64 :=
    (encodeArguments before live).2.2.1.trans stack
  have canonicalTarget : canonical (middle.rip + 5#64 + (4688#64 - 66#64)) = true := by
    have equality : middle.rip + 5#64 + (4688#64 - 66#64) = encodeBase base := by rw [pos]; unfold encodeBase; bv_omega
    rw [equality]
    exact target
  have ready := callPlacement layout (path.keepsCode layout text) (off := 61) (disp := 4688#64 - 66#64)
    (by decide) pos control.2 sp canonicalTarget
  have joined := path.append (CallerReplay.call ready (by decide) entry_decodes.2.2.2.2.2.2.1)
  obtain ⟨entered, run, wherePC, regs, running, kept⟩ := joined.runInCaller text env tick
  have binding := encode_call_bindings live ready
  have actualStack : (X86.step (seedCall (4688#64 - 66#64)) middle).regs.get .rsp = root.regs.get .rsp - 256#64 := by
    rw [binding.2.2.2.2.1, stack, BitVec.sub_sub]
    rfl
  have observed : first ++ [(middle.rip, seedCall (4688#64 - 66#64), seedCallAccess middle)] =
      encodeEvents base (root.regs.get .rsp) := by
    rw [trace, pos, seedCallAccess, sp]
    simp (config := {decide := true}) [encodeEvents, encodeSetup, callEvent, seedCallAccess,
      observeScalarCode, localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step_mov, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q, pc, BitVec.add_assoc]
  exact ⟨_, entered, run, ⟨wherePC.trans binding.1, running.trans binding.2.1,
    (congrArg (fun r => r.get .rdi) regs).trans (binding.2.2.1.trans (congrArg (· + 64#64) stack)),
    (congrArg (fun r => r.get .rsi) regs).trans (binding.2.2.2.1.trans result),
    (congrArg (fun r => r.get .rsp) regs).trans actualStack,
    (scheduledReturnWord layout actualStack regs kept).trans binding.2.2.2.2.2⟩,
    by rw [List.length_append, count]; rfl, observed,
    callMemory layout control.2 canonicalTarget sp (encodeArguments before live).2.2.2 kept⟩

end Crypto.Ed25519.PublicKey.X86_64.Qualified
