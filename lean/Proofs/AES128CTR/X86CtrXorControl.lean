import Proofs.AES128CTR.X86CtrXorEntry

namespace Crypto.AES128CTR.X86_64

set_option maxRecDepth 8192

open X86
open Crypto.Reference (CTRIncrement)
open Crypto.ChaCha20.X86_64 (execute)

def ctrEmptyCheck : List Instr :=
  [⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩, ⟨.jcc .e 0xa4#64, 6⟩]

def ctrIndexReset : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩

def ctrIncrementGate : List Instr :=
  [⟨.bin .cmp .q (.mem {base := some .rsp, disp := 64#64}) (.imm 0#64), 6⟩, ⟨.jcc .ne 10#64, 2⟩]

def ctrFullJump : Instr := ⟨.jmp (.rel 17#64), 2⟩

def ctrStageLatch : List Instr :=
  [⟨.bin .add .d (.reg .rcx) (.imm 16#64), 3⟩, ⟨.bin .cmp .d (.reg .rcx) (.imm 64#64), 3⟩, ⟨.jcc .b (-64#64), 2⟩]

def ctrEncryptArguments : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩]

def ctrEncryptCall : Instr := ⟨.call (.rel 0x6e#64), 5⟩

theorem ctr_control_code_bound :
    ((ctrXorInstructions.drop 16).take 3).mapM decodeChunk = some (ctrEmptyCheck ++ [ctrIndexReset]) ∧
    ((ctrXorInstructions.drop 25).take 2).mapM decodeChunk = some ctrIncrementGate ∧
    ctrXorInstructions[29]?.bind decodeChunk = some ctrFullJump ∧
    ((ctrXorInstructions.drop 35).take 3).mapM decodeChunk = some ctrStageLatch ∧
    ((ctrXorInstructions.drop 38).take 3).mapM decodeChunk = some (ctrEncryptArguments ++ [ctrEncryptCall]) := by
  decide +kernel

theorem ctr_pc_plus (base : Val) (offset bytes : Nat) :
    ctrXorPC base offset + BitVec.ofNat 64 bytes = ctrXorPC base (offset + bytes) := by
  rw [ctrXorPC, ctrXorPC, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem ctr_empty_check_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x2c)
    (exit : canonical (ctrXorPC base 0xd9) = true) :
    let out := execute ctrEmptyCheck s
    out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = ctrXorPC base (if s.regs.get .r13 = 0#64 then 0xd9 else 0x35) := by
  simp only [ctrEmptyCheck, execute, List.foldl_cons, List.foldl_nil]
  rw [step_test_reg_reg .q .r13 .r13 live]
  have target : s.rip + 3#64 + BitVec.ofNat 64 6 + 0xa4#64 = ctrXorPC base 0xd9 := by
    rw [pc, ctr_pc_plus, ctr_pc_plus, ctr_pc_plus]
  rw [step_jcc _ _ (by exact live) (fun _ => by rwa [target])]
  have next : s.rip + 3#64 + BitVec.ofNat 64 6 = ctrXorPC base 0x35 := by rw [pc, ctr_pc_plus, ctr_pc_plus]
  have taken : ctrXorPC base 0x35 + 0xa4#64 = ctrXorPC base 0xd9 := ctr_pc_plus base 0x35 0xa4
  simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Cpu.getReg, Value.trunc_q, live, next, taken]
  by_cases empty : s.regs.get .r13 = 0#64 <;> simp [empty]

theorem ctr_reset_index_effect (s : Cpu) (live : s.ms = none) :
    let out := step ctrIndexReset s
    out.regs = s.regs.set .rcx 0#64 ∧ out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 2#64 := by
  exact mix_reset_effect s live

theorem mode_compare (s : Cpu) (live : s.ms = none) :
    step (ctrIncrementGate.head (by decide)) s = {s with
      flags := Flags.sub .q (s.mem.readSize .q (ctrModeAddress s)) 0#64 s.flags
      rip := s.rip + 6#64} := by
  simp [ctrIncrementGate, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, ctrModeAddress, Ea.addr,
    Ea.offset, wellFormed2, Operand.isMem, Cpu.setFlags, Cpu.setRip]

private theorem increment_gate_split (s : Cpu) :
    execute ctrIncrementGate s = step ⟨.jcc .ne 10#64, 2⟩ (step (ctrIncrementGate.head (by decide)) s) := rfl

private def isLow32 : CTRIncrement → Bool
  | .full => false
  | .low32 => true

private theorem mode_condition (f : Flags) (mode : CTRIncrement) :
    Cc.ne.eval (Flags.sub .q (ctrModeWord mode) 0#64 f) = isLow32 mode := by
  cases mode <;> rfl

set_option maxHeartbeats 650000 in
theorem ctr_increment_gate_effect (base : Val) (s : Cpu) (mode : CTRIncrement) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base 0x4c) (value : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (jump : canonical (ctrXorPC base 0x5e) = true) :
    let out := execute ctrIncrementGate s
    out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none ∧ out.rip = ctrXorPC base (incrementOffset mode) := by
  let ready := step (ctrIncrementGate.head (by decide)) s
  have stepEffect : ready = _ := mode_compare s live
  have target : ready.rip + BitVec.ofNat 64 2 + 10#64 = ctrXorPC base 0x5e := by
    rw [stepEffect]
    change s.rip + 6#64 + BitVec.ofNat 64 2 + 10#64 = _
    rw [pc, ctr_pc_plus, ctr_pc_plus, ctr_pc_plus]
  have next : ready.rip + BitVec.ofNat 64 2 = ctrXorPC base 0x54 := by
    rw [stepEffect]
    change s.rip + 6#64 + BitVec.ofNat 64 2 = _
    rw [pc, ctr_pc_plus, ctr_pc_plus]
  have condition : Cc.ne.eval ready.flags = isLow32 mode := by
    have flags : ready.flags = Flags.sub .q (s.mem.readSize .q (ctrModeAddress s)) 0#64 s.flags := congrArg Cpu.flags stepEffect
    exact (congrArg Cc.ne.eval (flags.trans (congrArg (fun w => Flags.sub .q w 0#64 s.flags) value))).trans
      (mode_condition s.flags mode)
  have frame : ready.regs = s.regs ∧ ready.mem = s.mem ∧ ready.ms = none := by rw [stepEffect]; exact ⟨rfl, rfl, live⟩
  simp only [increment_gate_split]
  change (step ⟨.jcc .ne 10#64, 2⟩ ready).regs = _ ∧ _
  rw [step_jcc _ _ frame.2.2 (fun _ => by rwa [target]), condition]
  cases mode
  · exact ⟨frame.1, frame.2.1, frame.2.2, next⟩
  · exact ⟨frame.1, frame.2.1, frame.2.2, target⟩

theorem ctr_full_jump_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x5c)
    (dest : canonical (ctrXorPC base 0x6f) = true) :
    step ctrFullJump s = {s with rip := ctrXorPC base 0x6f} := by
  have jump : s.rip + BitVec.ofNat 64 2 + 17#64 = ctrXorPC base 0x6f := by rw [pc, ctr_pc_plus, ctr_pc_plus]
  simp [ctrFullJump, X86.step, Cpu.stopped, live, jump, dest, Cpu.setRipChecked]

end Crypto.AES128CTR.X86_64
