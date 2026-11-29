import Proofs.HKDFSHA256.X86ExpandLoopCode

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (routineAddress decodeRange LinkedExecution RangeReady rangeStates
  rangeAddresses rangeEvents range_ready_of_events linked_ready_range_executes localBodies localAccesses
  ReadWord WriteWord word_rights move_reg q_trunc)
open scoped Crypto.HMACSHA256.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

private abbrev progressEa : Ea := {base := some .rsp, disp := 96#64}

def outputSetupCode : List Instr := [
  ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩,
  ⟨.bin .sub .q (.reg .rcx) (.mem progressEa), 5⟩,
  ⟨.mov .d (.reg .rax) (.imm 32#64), 5⟩,
  ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩,
  ⟨.cmov .a .q .rcx (.reg .rax), 4⟩,
  ⟨.lea .q .rsi {base := some .rsp, disp := 64#64}, 5⟩,
  ⟨.lea .q .rdi {base := some .r13, disp := 24#64}, 4⟩,
  ⟨.bin .add .q (.reg .rdi) (.mem progressEa), 5⟩]

def stepLoopCode : List Instr := [
  ⟨.bin .add .q (.mem progressEa) (.imm 32#64), 6⟩,
  ⟨.un .inc .q (.reg .r15), 3⟩,
  ⟨.jmp (.rel (-289#64)), 5⟩]

def successCode : List Instr := [⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩]

theorem output_setup_decoded : decodeRange expand 0x199 8 = some outputSetupCode := by decide +kernel
theorem step_loop_decoded : decodeRange expand 0x1bd 3 = some stepLoopCode := by decide +kernel
theorem success_decoded : decodeRange expand 0x1cb 1 = some successCode := by decide +kernel

def loopProduced (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rsp + 96#64)
def remaining (s : Cpu) : Val := s.regs.get .r14 - loopProduced s
def outputArgs (s : Cpu) : Cpu := X86.run outputSetupCode s
def stepped (s : Cpu) : Cpu := X86.run stepLoopCode s
def successState (s : Cpu) : Cpu := {s with regs := s.regs.set .rax 0#64, rip := s.rip + 5#64}

theorem sub_progress (s : Cpu) (live : s.ms = none) :
    step outputSetupCode[1] s =
      {s with
        regs := s.regs.set .rcx (s.regs.get .rcx - loopProduced s)
        flags := Flags.sub .q (s.regs.get .rcx) (loopProduced s) s.flags
        rip := s.rip + 5#64} := by
  simp [outputSetupCode, loopProduced, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Ea.addr, Ea.offset, Value.writeView,
    Flags.subResult, q_trunc]

theorem move_maximum (s : Cpu) (live : s.ms = none) :
    step outputSetupCode[2] s = {s with regs := s.regs.set .rax 32#64, rip := s.rip + 5#64} := by
  simp [outputSetupCode, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc]
  rfl

theorem compare_maximum (s : Cpu) (live : s.ms = none) :
    step outputSetupCode[3] s =
      {s with flags := Flags.sub .q (s.regs.get .rcx) (s.regs.get .rax) s.flags, rip := s.rip + 3#64} := by
  simp [outputSetupCode, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setRip, Cpu.setFlags]

theorem select_maximum (s : Cpu) (live : s.ms = none) :
    step outputSetupCode[4] s =
      {s with
        regs := if !s.flags.cf && !s.flags.zf then s.regs.set .rcx (s.regs.get .rax) else s.regs
        rip := s.rip + 4#64} := by
  simp [outputSetupCode, step, Cpu.stopped, live, Cc.eval, Cpu.readOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Value.writeView]
  split <;> rfl

theorem add_progress (s : Cpu) (live : s.ms = none) :
    step outputSetupCode[7] s =
      {s with
        regs := s.regs.set .rdi (s.regs.get .rdi + loopProduced s)
        flags := Flags.add .q (s.regs.get .rdi) (loopProduced s) s.flags
        rip := s.rip + 5#64} := by
  simp [outputSetupCode, loopProduced, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Ea.addr, Ea.offset, Value.writeView,
    Flags.addResult, q_trunc]

private theorem above_amount (a : Val) (flags : Flags) :
    (!(Flags.sub .q a 32#64 flags).cf && !(Flags.sub .q a 32#64 flags).zf) = decide (32 < a.toNat) := by
  have zero : (a - 32#64 == (0 : Val)) = decide (a.toNat = 32) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have sum := BitVec.sub_add_cancel a 32#64
      rw [show a - 32#64 = 0#64 from h, BitVec.zero_add] at sum
      exact congrArg BitVec.toNat sum.symm
    · intro h
      have a' : a = 32#64 := BitVec.eq_of_toNat_eq h
      rw [a', BitVec.sub_self]
      rfl
  simp only [Flags.sub, Flags.fromResult, Flags.subCF, Flags.subResult, Value.uval, Value.isZero, q_trunc]
  change (!decide (a.toNat < 32) && !(a - 32#64 == (0 : Val))) = _
  rw [zero]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

structure OutputEffect (s : Cpu) : Prop where
  pc : (outputArgs s).rip = s.rip + 34#64
  sp : (outputArgs s).regs.get .rsp = s.regs.get .rsp
  live : (outputArgs s).ms = none
  df : (outputArgs s).flags.df = s.flags.df
  memory : (outputArgs s).mem = s.mem
  count : (outputArgs s).regs.get .rcx = if 32 < (remaining s).toNat then 32#64 else remaining s
  source : (outputArgs s).regs.get .rsi = s.regs.get .rsp + 64#64
  dest : (outputArgs s).regs.get .rdi = s.regs.get .r13 + 24#64 + loopProduced s
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rsi → r ≠ .rdi → (outputArgs s).regs.get r = s.regs.get r

def outputModel (s : Cpu) : Cpu :=
  let remain := remaining s
  let produced := loopProduced s
  let len := s.regs.get .r14
  let dst := s.regs.get .r13 + 24#64
  let initial := ((s.regs.set .rcx len).set .rcx remain).set .rax 32#64
  let chosen := if 32 < remain.toNat then initial.set .rcx 32#64 else initial
  let args := ((chosen.set .rsi (s.regs.get .rsp + 64#64)).set .rdi dst).set .rdi (dst + produced)
  {s with
    regs := args
    flags := Flags.add .q dst produced (Flags.sub .q remain 32#64 (Flags.sub .q len produced s.flags))
    rip := s.rip + 34#64}

theorem output_args_model (s : Cpu) (live : s.ms = none) : outputArgs s = outputModel s := by
  unfold outputArgs
  change step outputSetupCode[7] (step outputSetupCode[6] (step outputSetupCode[5] (step outputSetupCode[4]
    (step outputSetupCode[3] (step outputSetupCode[2] (step outputSetupCode[1] (step outputSetupCode[0] s))))))) = _
  have first : outputSetupCode[0] = ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩ := rfl
  have key : outputSetupCode[5] = ⟨.lea .q .rsi {base := some .rsp, disp := 64#64}, 5⟩ := rfl
  have dest : outputSetupCode[6] = ⟨.lea .q .rdi {base := some .r13, disp := 24#64}, 4⟩ := rfl
  rw [first, move_reg _ _ _ _ live, sub_progress, move_maximum, compare_maximum, select_maximum]
  all_goals try exact live
  simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne, loopProduced, above_amount, decide_eq_true_eq]
  by_cases small : 32 < (remaining s).toNat
  · have h : 32 < (s.regs.get .r14 - s.mem.readSize .q (s.regs.get .rsp + 96#64)).toNat := small
    rw [if_pos h, key, lea_reg, dest, lea_reg, add_progress]
    all_goals try exact live
    simp (config := {decide := true}) only [outputModel, if_pos small, if_pos h, loopProduced, remaining,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]
    rfl
  · have h : ¬ 32 < (s.regs.get .r14 - s.mem.readSize .q (s.regs.get .rsp + 96#64)).toNat := small
    rw [if_neg h, key, lea_reg, dest, lea_reg, add_progress]
    all_goals try exact live
    simp (config := {decide := true}) only [outputModel, if_neg small, if_neg h, loopProduced, remaining,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]
    rfl

theorem output_effect (s : Cpu) (live : s.ms = none) : OutputEffect s := by
  have model := output_args_model s live
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [model]
  all_goals try rfl
  · by_cases large : 32 < (remaining s).toNat <;>
      simp (config := {decide := true}) only [outputModel, large, if_true, if_false, Regs.get_set_ne]
  · exact live
  · by_cases large : 32 < (remaining s).toNat <;>
      simp (config := {decide := true}) only [outputModel, large, if_true, if_false,
        Regs.get_set_same, Regs.get_set_ne]
  · intro r noA noC noS noD
    by_cases large : 32 < (remaining s).toNat <;>
      simp only [outputModel, large, if_true, if_false, Regs.get_set_ne _ _ _ _ noA.symm,
        Regs.get_set_ne _ _ _ _ noC.symm, Regs.get_set_ne _ _ _ _ noS.symm, Regs.get_set_ne _ _ _ _ noD.symm]

theorem step_progress (s : Cpu) (live : s.ms = none) :
    step stepLoopCode[0] s =
      {s with
        mem := s.mem.writeSize .q (s.regs.get .rsp + 96#64) (loopProduced s + 32#64)
        flags := Flags.add .q (loopProduced s) 32#64 s.flags
        rip := s.rip + 6#64} := by
  simp [stepLoopCode, loopProduced, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Ea.addr, Ea.offset, Flags.addResult, q_trunc]

theorem step_count (s : Cpu) (live : s.ms = none) :
    step stepLoopCode[1] s =
      {s with
        regs := s.regs.set .r15 (s.regs.get .r15 + 1#64)
        flags := Flags.inc .q (s.regs.get .r15) s.flags
        rip := s.rip + 3#64} := by
  simp [stepLoopCode, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.inc, Flags.addResult, Value.writeView]

private theorem jump_back (s : Cpu) (dist : Val) (live : s.ms = none)
    (target : canonical (s.rip + 5#64 + dist) = true) :
    step ⟨.jmp (.rel dist), 5⟩ s = {s with rip := s.rip + 5#64 + dist} := by
  simp [step, Cpu.stopped, live, Cpu.setRipChecked, Cpu.setRip, target]

theorem step_state_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip - 275#64) = true) :
    stepped s =
      {s with
        mem := s.mem.writeSize .q (s.regs.get .rsp + 96#64) (loopProduced s + 32#64)
        regs := s.regs.set .r15 (s.regs.get .r15 + 1#64)
        flags := Flags.inc .q (s.regs.get .r15) (Flags.add .q (loopProduced s) 32#64 s.flags)
        rip := s.rip - 275#64} := by
  unfold stepped
  change step stepLoopCode[2] (step stepLoopCode[1] (step stepLoopCode[0] s)) = _
  rw [step_progress s live, step_count]
  all_goals try exact live
  have jump : stepLoopCode[2] = ⟨.jmp (.rel (-289#64)), 5⟩ := rfl
  have delta : (6#64 + (3#64 + (5#64 + -289#64))) = -275#64 := by decide +kernel
  rw [jump, jump_back]
  · simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, delta]
  · exact live
  · simpa only [BitVec.sub_eq_add_neg, BitVec.add_assoc, delta] using target

theorem success_effect (s : Cpu) (live : s.ms = none) : X86.run successCode s = successState s := by
  change step ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩ s = successState s
  rw [X86.step_mov_reg_imm .d .rax 0#64 live]
  rfl

end Crypto.HKDFSHA256.X86_64
