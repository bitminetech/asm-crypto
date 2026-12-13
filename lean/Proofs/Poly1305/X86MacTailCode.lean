import Proofs.Poly1305.X86MacAbsorb

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event dataAccesses operandAccess byteView_write64 byteView_write)
open Crypto.ChaCha20.X86_64 (execute fromReg)

private theorem mac_clear_step (s : Cpu) (offset : Word) (live : s.ms = none) :
    step ⟨.mov .q (stackOperand offset) (.imm 0#64), 9⟩ s =
      { s with mem := s.mem.writeSize .q (s.regs.get .rsp + offset) 0#64, rip := s.rip + 9#64 } := by
  rw [step_mov s _ _ _ live rfl rfl]
  simp [stackOperand, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, fromReg, Ea.addr, Ea.offset,
    Value.trunc_q, BitVec.add_comm]

private theorem mac_marker_step (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .b (indexMemory .rsp .r14 64#64) (.imm 1#64), 6⟩ s =
      { s with mem := s.mem.write (macTailTarget s + s.regs.get .r14) 1#8, rip := s.rip + 6#64 } := by
  simp [step, live, Cpu.stopped, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Mem.writeSize, Mem.writeN,
    macTailTarget, indexMemory, Ea.addr, Ea.offset, Scale.toVal, Size.bytes, Value.trunc, Size.mask, wellFormed2,
    Operand.isMem, BitVec.add_assoc, BitVec.add_comm]
  congr 1
  ac_rfl

private theorem mac_index_zero (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s =
      { s with
        regs := s.regs.set .rcx 0#64
        rip := s.rip + 2#64
        flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } := by
  rw [step_xor_reg_reg _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem mac_tail_setup_effect (s : Cpu) (live : s.ms = none) :
    let out := execute macTailSetup s
    out.mem = (s.mem.writeSize .q (macTailTarget s) 0#64).writeSize .q (macTailTarget s + 8#64) 0#64 ∧
    out.rip = s.rip + 30#64 ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp ∧
    out.regs.get .rcx = 0#64 ∧ macTailSource out = s.regs.get .rbp + (s.regs.get .r13 &&& (-16#64)) ∧
    out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.get .r14 = s.regs.get .r14 := by
  simp only [macTailSetup, execute, List.foldl_cons, List.foldl_nil, addReg]
  simp (config := {decide := true}) [mac_clear_step, move_effect, round_count_effect, step_add_reg_reg, mac_index_zero,
    Live, live, Cpu.getReg, Cpu.undefBit, Value.trunc_q, Value.writeView_q, Flags.addResult,
    macTailSource, macTailTarget, Regs.get_set_ne, BitVec.add_assoc, BitVec.add_comm, BitVec.reduceAdd]
  constructor
  · rw [← BitVec.add_assoc 8#64 64#64]
    rfl
  · rw [show 2#64 + (3#64 + (4#64 + (3#64 + (9#64 + (s.rip + 9#64))))) =
      s.rip + (2#64 + (3#64 + (4#64 + (3#64 + (9#64 + 9#64))))) by ac_rfl]
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5700000 in
theorem mac_tail_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute macTailArgs s
    out.mem = macControlMemory (s.mem.write (macTailTarget s + s.regs.get .r14) 1#8) (s.regs.get .rsp) 16#64 0#64 ∧
    out.rip = s.rip + 38#64 ∧ out.ms = none ∧
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rdi = s.regs.get .rsp ∧
    out.regs.get .rsi = macTailTarget s ∧ out.regs.get .rdx = macControl (s.regs.get .rsp) ∧
    out.regs.get .r12 = s.regs.get .r12 := by
  simp only [macTailArgs, macControlArgs, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [mac_marker_step, move_effect, immediate_effect, step_lea, macControl, macControlMemory,
    save_word_effect, store_immediate_effect, lea_word_effect,
    Live, live, Value.trunc, Size.mask, Value.writeView_q, macTailTarget, fromReg, Ea.offset,
    Regs.get_set_ne, BitVec.add_assoc, BitVec.add_comm, BitVec.reduceAdd]
  all_goals first | rfl | ac_rfl

theorem mac_tail_setup_accesses (s : Cpu) (live : s.ms = none) :
    dataEvents macTailSetup s = some [writeWord (macTailTarget s), writeWord (macTailTarget s + 8#64)] := by
  let first := step ⟨.mov .q (stackOperand 64#64) (.imm 0#64), 9⟩ s
  change some [writeWord ((fromReg .rsp 64#64).addr s (s.rip + BitVec.ofNat 64 9)),
    writeWord ((fromReg .rsp 72#64).addr first (first.rip + BitVec.ofNat 64 9))] = _
  rw [show first = _ from mac_clear_step s 64#64 live]
  simp (config := {decide := true}) [dataAccesses, operandAccess, writeWord, mac_clear_step, live, Cpu.stopped,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, macTailTarget, stackOperand, fromReg, Ea.addr,
    Ea.offset, Size.bytes, Value.trunc, BitVec.add_assoc, BitVec.add_comm, BitVec.reduceAdd]
  rw [← BitVec.add_assoc 8#64 64#64]
  rfl

theorem mac_tail_copy_accesses (s : Cpu) (live : s.ms = none) :
    dataEvents macTailCopy s = some [⟨false, macTailSource s + s.regs.get .rcx, 1⟩, ⟨true, macTailTarget s + s.regs.get .rcx, 1⟩] := by
  simp only [macTailCopy, dataEvents, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses]
  simp (config := {decide := true}) [dataAccesses, operandAccess, step, live, Cpu.stopped, Cpu.readOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Regs.get_set_ne, Value.zext, Value.writeView, macTailSource, macTailTarget,
    indexMemory, Ea.addr, Ea.offset, Scale.toVal, Size.bytes, BitVec.add_assoc, BitVec.add_comm]
  ac_rfl

theorem mac_tail_args_accesses (s : Cpu) (live : s.ms = none) :
    dataEvents macTailArgs s = some [⟨true, macTailTarget s + s.regs.get .r14, 1⟩,
      writeWord (macControl (s.regs.get .rsp)), writeWord (s.regs.get .rsp + 88#64)] := by
  let pre := macTailArgs.take 4
  have code : macTailArgs = pre ++ macControlArgs 0#64 := by decide
  have mark : dataEvents pre s = some [⟨true, macTailTarget s + s.regs.get .r14, 1⟩] := by
    change some ([⟨true, (Ea.addr {base := some .rsp, index := some .r14, disp := 64#64} s (s.rip + 6#64)), 1⟩] :
      List DataAccess) = _
    simp (config := {decide := true}) [macTailTarget, Ea.addr, Ea.offset, Scale.toVal, BitVec.add_assoc, BitVec.add_comm]
    ac_rfl
  let work := execute pre s
  have regs : work.regs.get .rsp = s.regs.get .rsp ∧ work.ms = none := by
    have head : pre = [⟨.mov .b (indexMemory .rsp .r14 64#64) (.imm 1#64), 6⟩, move .rdi .rsp,
        leaWord .rsi .rsp 64#64 5, immediate .rdx 16#64] := by decide
    simp (config := {decide := true}) [work, head, execute, mac_marker_step, move_effect, lea_word_effect,
      immediate_effect, live, Value.trunc, Size.mask, Regs.get_set_ne]
  rw [code, dataEvents_append, mark]
  change (dataEvents (macControlArgs 0#64) work).map (_ ++ ·) = _
  rw [mac_control_args_accesses work 0#64 regs.2, regs.1]
  rfl

end Crypto.Poly1305.X86_64
