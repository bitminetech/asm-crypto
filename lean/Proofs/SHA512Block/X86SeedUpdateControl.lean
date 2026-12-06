import Proofs.SHA512Block.X86SeedUpdatePublicTrace

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline

structure UpdateGuardView (s out : Cpu) (offset : Val) : Prop where
  pc : out.rip = s.rip + offset
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none
  source : out.regs.get .rbp = s.regs.get .rbp
  state : out.regs.get .rbx = s.regs.get .rbx
  length : out.regs.get .r12 = s.regs.get .r12


theorem updateNoPartial_effect (s : Cpu) (live : s.ms = none)
    (empty : s.regs.get .r13 = 0#64) (target : canonical (s.rip + 79#64) = true) :
    UpdateGuardView s (run updateNoPartialCode s) 79#64 := by
  change UpdateGuardView s
    (step ⟨.jcc .e 74#64, 2⟩ (step ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩ s)) _
  rw [step_test_reg_reg .q .r13 .r13 live,
    step_jcc _ _ (by exact live) (fun _ => by simpa only [BitVec.add_assoc] using target)]
  constructor <;> simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Cpu.getReg,
    Value.trunc_q, live, empty, BitVec.add_assoc]

theorem updateNoBlocks_effect (s : Cpu) (live : s.ms = none)
    (count : s.regs.get .r12 = 32#64) (target : canonical (s.rip + 30#64) = true) :
    UpdateGuardView s (run updateNoBlocksCode s) 30#64 := by
  let mov : Instr := ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩
  let shift : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 7#8), 4⟩
  let moved := step mov s
  let shifted := step shift moved
  have move : moved = {s with regs := s.regs.set .rdx 32#64, rip := s.rip + 3#64} := by
    simp [moved, mov, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q, count]
  have shiftEffect : shifted.rip = s.rip + 7#64 ∧ shifted.ms = none ∧ shifted.flags.zf = true ∧
      shifted.regs = s.regs.set .rdx 0#64 := by
    simp (config := {decide := true}) [shifted, move, shift, step, Cpu.stopped, live, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.getReg,
      Flags.shiftCount, Value.trunc_q, Value.writeView, Regs.get_set_same,
      BitVec.add_assoc]
    rfl
  change UpdateGuardView s (step ⟨.jcc .e 21#64, 2⟩ shifted) _
  rw [step_jcc _ _ shiftEffect.2.1 (fun _ => by rw [shiftEffect.1]; simpa only [BitVec.add_assoc] using target)]
  constructor <;> simp [Cc.eval, shiftEffect.1, shiftEffect.2.1, shiftEffect.2.2.1, shiftEffect.2.2.2,
    Regs.get_set_ne, BitVec.add_assoc]

open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state enteredCaller callerStack)

structure SeedUpdateData (s : Cpu) : Prop where
  live : s.ms = none
  count : updateCountWord (updateSaved s) = 0#64
  length : updateLengthWord (updateSaved s) = 32#64
  noPartialPC : canonical (s.rip + 126#64) = true
  noBlocksPC : canonical (s.rip + 156#64) = true
  copyPC : canonical (s.rip + 167#64) = true
  copyExitPC : canonical (s.rip + 189#64) = true
  apart : ∀ i : Fin 32, 32 ≤
    (s.regs.get .rsi + updateOffsetWord (updateSaved s) + BitVec.ofNat 64 i.val - (s.regs.get .rdi + 72#64)).toNat

structure SeedUpdateView (s : Cpu) : Prop where
  savedPC : (updateSaved s).rip = s.rip + 14#64
  state : (updateSaved s).regs.get .rdi = s.regs.get .rdi
  descriptor : (updateSaved s).regs.get .rsi = s.regs.get .rsi
  partialPC : (updateDescriptor s).rip = s.rip + 47#64
  blocksPC : (updateSkippedPartial s).rip = s.rip + 126#64
  argsPC : (updateSkippedBlocks s).rip = s.rip + 156#64
  copyPC : (updateCopyStart s).rip = s.rip + 167#64
  copySource : (updateCopyStart s).regs.get .rbp = s.regs.get .rsi + updateOffsetWord (updateSaved s)
  copyDest : (updateCopyStart s).regs.get .rdi = s.regs.get .rdi + 72#64
  restorePC : (updateCopied s).rip = s.rip + 189#64
  restoreStack : (updateCopied s).regs.get .rsp = callerStack s 8#64
  copyInput : SeedCopyInput (updateCopyStart s)

private theorem offsetCongr {a b : Val} (same : a = b) (n : Val) : a + n = b + n :=
  congrArg (· + n) same

set_option maxRecDepth 8192 in
theorem seedUpdate_control (s : Cpu) (ready : SeedUpdateData s) : SeedUpdateView s := by
  let saved := updateSaved s
  let desc := updateDescriptor s
  let part := updateSkippedPartial s
  let blocks := updateSkippedBlocks s
  let copy := updateCopyStart s
  have savedEq : saved = enteredCaller s 8#64 4 := caller_enter_execution s 8#64 4 ready.live
  have initial := entered_caller_state s 8#64 4
  have savedPC : saved.rip = s.rip + 14#64 := by rw [savedEq]; exact initial.2.1
  have savedLive : saved.ms = none := by rw [savedEq, initial.1]; exact ready.live
  have savedState : saved.regs.get .rdi = s.regs.get .rdi := by
    rw [savedEq, initial.2.2.1]
    exact Regs.get_set_ne _ _ _ _ (by decide)
  have savedDesc : saved.regs.get .rsi = s.regs.get .rsi := by
    rw [savedEq, initial.2.2.1]
    exact Regs.get_set_ne _ _ _ _ (by decide)
  have savedStack : saved.regs.get .rsp = callerStack s 8#64 := by
    rw [savedEq, initial.2.2.1, Regs.get_set_same]
  have d : UpdateDescriptorView saved desc := updateDescriptor_effect saved savedLive
  have descPC : desc.rip = s.rip + 47#64 := by calc
    desc.rip = (s.rip + 14#64) + 33#64 := d.pc.trans (offsetCongr savedPC _)
    _ = s.rip + 47#64 := by rw [BitVec.add_assoc]; rfl
  have length : desc.regs.get .r12 = 32#64 := d.length.trans ready.length
  have empty : desc.regs.get .r13 = 0#64 := by rw [d.count, ready.count]; rfl
  have p : UpdateGuardView desc part 79#64 :=
    updateNoPartial_effect desc d.live empty (by rw [descPC, BitVec.add_assoc]; exact ready.noPartialPC)
  have partPC : part.rip = s.rip + 126#64 := by rw [p.pc, descPC, BitVec.add_assoc]; rfl
  have b : UpdateGuardView part blocks 30#64 :=
    updateNoBlocks_effect part p.live (p.length.trans length)
      (by rw [partPC, BitVec.add_assoc]; exact ready.noBlocksPC)
  have blocksPC : blocks.rip = s.rip + 156#64 := by rw [b.pc, partPC, BitVec.add_assoc]; rfl
  have c : UpdateCopyArgsView blocks copy := updateCopyArgs_effect blocks b.live
  have copyPC : copy.rip = s.rip + 167#64 := by rw [c.pc, blocksPC, BitVec.add_assoc]; rfl
  have source : copy.regs.get .rbp = s.regs.get .rsi + updateOffsetWord saved :=
    c.source.trans (b.source.trans (p.source.trans (d.source.trans (congrArg (· + updateOffsetWord saved) savedDesc))))
  have dest : copy.regs.get .rdi = s.regs.get .rdi + 72#64 :=
    c.dest.trans (offsetCongr (b.state.trans (p.state.trans (d.state.trans savedState))) _)
  have copyReady : SeedCopyInput copy := by
    refine ⟨c.live, ?_, ?_, ?_, fun i => ?_⟩
    · rw [c.count, b.length, p.length, length]; rfl
    · rw [copyPC]; exact ready.copyPC
    · rw [copyPC, BitVec.add_assoc]; exact ready.copyExitPC
    · rw [source, dest]; exact ready.apart i
  have output := seedCopyDone_bytes copy copyReady
  have restorePC : (updateCopied s).rip = s.rip + 189#64 := by
    change (seedCopyDone copy).rip = _
    rw [output.1, copyPC, BitVec.add_assoc]; rfl
  let last := seedCopyPrefix copy 32
  have lastView := seedCopyPrefix_effect copy copyReady 32 (by decide)
  have test := copyTest_effect last lastView.live (by rw [lastView.pc]; exact copyReady.exit)
  have restoreStack : (updateCopied s).regs.get .rsp = callerStack s 8#64 := by
    change (copyTested last).regs.get .rsp = _
    rw [test.registers, lastView.stack, c.stack, b.stack, p.stack, d.stack, savedStack]
  exact ⟨savedPC, savedState, savedDesc, descPC, partPC, blocksPC, copyPC, source, dest,
    restorePC, restoreStack, copyReady⟩

set_option maxRecDepth 8192 in
theorem seedUpdate_linkedReplayPublicFromMetadata_count {base a b s t}
    (ps : SeedUpdatePlacement base a s) (pt : SeedUpdatePlacement base b t)
    (is : SeedUpdateData s) (it : SeedUpdateData t) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (state : s.regs.get .rdi = t.regs.get .rdi)
    (desc : s.regs.get .rsi = t.regs.get .rsi)
    (offset : updateOffsetWord (updateSaved s) = updateOffsetWord (updateSaved t)) :
    ∃ code es, MachineSeedReplay seedDecode updateImage base a s code es (updateReturned s) ∧
      MachineSeedReplay seedDecode updateImage base b t code es (updateReturned t) ∧ es.length ≤ 656 := by
  have vs := seedUpdate_control s is
  have vt := seedUpdate_control t it
  apply seedUpdate_linkedReplayPublic_count ps pt vs.copyInput vt.copyInput
  have matchPC (n : Val) {x y : Val} (xs : x = s.rip + n) (yt : y = t.rip + n) : x = y :=
    xs.trans ((offsetCongr pc n).trans yt.symm)
  have source : (updateCopyStart s).regs.get .rbp = (updateCopyStart t).regs.get .rbp := by
    rw [vs.copySource, vt.copySource, desc, offset]
  have stack : callerStack s 8#64 = callerStack t 8#64 := by
    unfold callerStack
    rw [sp]
  exact ⟨is.live, it.live, pc, sp, matchPC _ vs.savedPC vt.savedPC, vs.state.trans (state.trans vt.state.symm),
    vs.descriptor.trans (desc.trans vt.descriptor.symm), matchPC _ vs.partialPC vt.partialPC,
    matchPC _ vs.blocksPC vt.blocksPC, matchPC _ vs.argsPC vt.argsPC,
    ⟨matchPC _ vs.copyPC vt.copyPC, source, vs.copyDest.trans ((offsetCongr state _).trans vt.copyDest.symm)⟩,
    matchPC _ vs.restorePC vt.restorePC, vs.restoreStack.trans (stack.trans vt.restoreStack.symm)⟩

set_option maxRecDepth 8192 in
theorem seedUpdate_linkedReplayPublicFromMetadata {base a b s t}
    (ps : SeedUpdatePlacement base a s) (pt : SeedUpdatePlacement base b t)
    (is : SeedUpdateData s) (it : SeedUpdateData t) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (state : s.regs.get .rdi = t.regs.get .rdi)
    (desc : s.regs.get .rsi = t.regs.get .rsi)
    (offset : updateOffsetWord (updateSaved s) = updateOffsetWord (updateSaved t)) :
    ∃ code es, MachineSeedReplay seedDecode updateImage base a s code es (updateReturned s) ∧
      MachineSeedReplay seedDecode updateImage base b t code es (updateReturned t) := by
  obtain ⟨code, es, a', b', _⟩ := seedUpdate_linkedReplayPublicFromMetadata_count ps pt is it pc sp state desc offset
  exact ⟨code, es, a', b'⟩

end Crypto.SHA512Block.X86_64
