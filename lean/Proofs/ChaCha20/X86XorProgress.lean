import Proofs.ChaCha20.X86XorCall
import Proofs.ChaCha20.X86XorLoop

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (q_trunc)

private theorem live_ms {s : Cpu} (h : s.stopped = false) : s.ms = none :=
  Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h)

private theorem trunc_d (v : Val) : Value.trunc .d v = (v.setWidth 32).setWidth 64 := by
  simp only [Value.trunc, Size.mask]
  bv_kernel

private theorem low_add (a b : Val) : (a + b).setWidth 32 = a.setWidth 32 + b.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64),
    Nat.add_mod]

theorem guard_effect (s : Cpu) (live : s.stopped = false) (exit : canonical (s.rip + 100#64) = true) :
    let t := execute inputGuard s
    t.rip = s.rip + (if streamLength s = 0 then 100#64 else 5#64) ∧
    t.mem = s.mem ∧ t.regs = s.regs ∧ t.stopped = false := by
  let test : Instr := ⟨.bin .test .q (.reg .r15) (.reg .r15), 3⟩
  let mid := step test s
  have ms := live_ms live
  have effect : mid = {s with
      flags := Flags.logic .q (s.regs.get .r15) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 3#64} := by
    change step ⟨.bin .test .q (.reg .r15) (.reg .r15), 3⟩ s = _
    rw [step_test_reg_reg _ _ _ ms]
    simp [Cpu.getReg, q_trunc]
  have taken : Cc.e.eval mid.flags = decide (streamLength s = 0) := by
    rw [effect]
    simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, q_trunc, streamLength]
    by_cases zero : s.regs.get .r15 = 0#64
    · simp [zero]
    · have notZero : (s.regs.get .r15).toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
      simp [zero, notZero]
  have arch : canonical (mid.rip + 2#64 + 95#64) = true := by
    rw [effect]
    simpa only [BitVec.add_assoc] using exit
  have result : execute inputGuard s = step ⟨.jcc .e 95#64, 2⟩ mid := rfl
  rw [result, step_jcc _ _ (by rw [effect]; exact ms) (fun _ => arch), taken, effect]
  by_cases empty : streamLength s = 0 <;> simp [empty, BitVec.add_assoc, live, Cpu.stopped, ms]

structure Selection (s t : Cpu) : Prop where
  live : t.stopped = false
  mem : t.mem = s.mem
  counter : streamCounter t = streamCounter s + 1
  regs : ∀ r, r ≠ .r12 → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + (if streamLength s < 64 then 48#64 else 9#64)

set_option maxHeartbeats 2700000 in
theorem select_effect (s : Cpu) (live : s.stopped = false) (tailPC : canonical (s.rip + 48#64) = true) :
    Selection s (execute selectChunk s) := by
  let inc : Instr := ⟨.un .inc .d (.reg .r12), 3⟩
  let mid := step inc s
  let cmp : Instr := ⟨.bin .cmp .q (.reg .r15) (.imm 64#64), 4⟩
  let tested := step cmp mid
  have ms := live_ms live
  have tick : mid = {s with
      regs := s.regs.set .r12 (((streamCounter s + 1).toBitVec).setWidth 64)
      flags := Flags.inc .d (Value.trunc .d (s.regs.get .r12)) s.flags
      rip := s.rip + 3#64} := by
    change step ⟨.un .inc .d (.reg .r12), 3⟩ s = _
    rw [step_inc_reg _ _ ms]
    simp [Cpu.getReg, Value.writeView, Flags.addResult, trunc_d, low_add, streamCounter, UInt32.toBitVec_add]
  have midMS : mid.ms = none := by rw [tick]; exact ms
  have kept : mid.regs.get .r15 = s.regs.get .r15 := by
    rw [tick]
    exact Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ .r15)
  have test : tested = {mid with flags := Flags.sub .q (s.regs.get .r15) 64#64 mid.flags, rip := mid.rip + 4#64} := by
    change step ⟨.bin .cmp .q (.reg .r15) (.imm 64#64), 4⟩ mid = _
    rw [step_cmp_reg_imm _ _ _ midMS]
    simp [Cpu.getReg, q_trunc, kept]
  have taken : Cc.b.eval tested.flags = decide (streamLength s < 64) := by
    rw [test, below]
    rfl
  have address : canonical (tested.rip + 2#64 + 39#64) = true := by
    rw [test, tick]
    simpa only [BitVec.add_assoc] using tailPC
  change Selection s (step ⟨.jcc .b 39#64, 2⟩ tested)
  rw [step_jcc _ _ (by rw [test]; exact midMS) (fun _ => address), taken, test, tick]
  refine ⟨live, rfl, ?_, ?_, ?_⟩
  · apply UInt32.eq_of_toBitVec_eq
    simp [streamCounter, Regs.get_set_same, UInt32.toBitVec_add]
  · intro r other
    exact Regs.get_set_ne _ _ _ _ other.symm
  · by_cases small : streamLength s < 64 <;> simp [small, BitVec.add_assoc]

theorem index_effect (s : Cpu) (live : s.stopped = false) :
    let t := step startIndex s
    copyIndex t = 0#64 ∧ t.mem = s.mem ∧ t.rip = s.rip + 2#64 ∧ t.stopped = false ∧
      ∀ r, r ≠ .rcx → t.regs.get r = s.regs.get r := by
  have liveState := live_ms live
  simp (config := { decide := true }) [startIndex, step, Cpu.stopped, liveState, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Value.trunc,
    Size.mask, Cpu.undefBit, copyIndex]
  intro r other
  exact Regs.get_set_ne _ _ _ _ (Ne.symm other)

structure Advance (s t : Cpu) : Prop where
  live : t.stopped = false
  mem : t.mem = s.mem
  source : t.regs.get .r13 = s.regs.get .r13 + 64#64
  target : t.regs.get .r14 = s.regs.get .r14 + 64#64
  count : streamLength t = streamLength s - 64
  pc : t.rip = s.rip - 63#64
  kept : ∀ r, r ≠ .r13 → r ≠ .r14 → r ≠ .r15 → t.regs.get r = s.regs.get r

private theorem advance_add (s : Cpu) (r : GPR) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg r) (.imm 64#64), 4⟩ s = {s with
      regs := s.regs.set r (s.regs.get r + 64#64)
      flags := Flags.add .q (s.regs.get r) 64#64 s.flags
      rip := s.rip + 4#64} := by
  simp [step, live, Cpu.stopped, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, wellFormed2, Operand.isMem, Value.writeView_q, q_trunc, Flags.addResult]

private theorem advance_sub (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg .r15) (.imm 64#64), 4⟩ s = {s with
      regs := s.regs.set .r15 (s.regs.get .r15 - 64#64)
      flags := Flags.sub .q (s.regs.get .r15) 64#64 s.flags
      rip := s.rip + 4#64} := by
  rw [step_sub_reg_imm _ _ _ live]
  simp [Cpu.getReg, q_trunc, Value.writeView_q, Flags.subResult]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem advance_effect (s : Cpu) (live : s.stopped = false) (full : 64 ≤ streamLength s)
    (back : canonical (s.rip - 63#64) = true) : Advance s (execute advanceStream s) := by
  let pre := execute (advanceStream.take 3) s
  have ms := live_ms live
  have effects : pre.regs =
      ((s.regs.set .r13 (s.regs.get .r13 + 64#64)).set .r14 (s.regs.get .r14 + 64#64)).set
        .r15 (s.regs.get .r15 - 64#64) ∧ pre.rip = s.rip + 12#64 ∧ pre.ms = none ∧ pre.mem = s.mem := by
    let a := step ⟨.bin .add .q (.reg .r13) (.imm 64#64), 4⟩ s
    let b := step ⟨.bin .add .q (.reg .r14) (.imm 64#64), 4⟩ a
    have done : pre = step ⟨.bin .sub .q (.reg .r15) (.imm 64#64), 4⟩ b := rfl
    rw [done]
    dsimp only [b, a]
    simp (disch := exact ms) only [advance_add, advance_sub]
    simp (config := { decide := true }) [BitVec.add_assoc, ms]
  obtain ⟨registers, prePC, preMS, preMem⟩ := effects
  have addr : pre.rip + 2#64 + -77#64 = s.rip - 63#64 := by
    rw [prePC, BitVec.sub_eq_add_neg]
    simp [BitVec.add_assoc]
  change Advance s (step ⟨.jmp (.rel (-77#64)), 2⟩ pre)
  rw [step_jmp_rel _ preMS (by rw [addr]; exact back), addr]
  refine ⟨by simp [Cpu.stopped, preMS], preMem, ?_, ?_, ?_, rfl, ?_⟩
  · change pre.regs.get .r13 = _
    rw [registers]
    simp (config := { decide := true })
  · change pre.regs.get .r14 = _
    rw [registers]
    simp (config := { decide := true })
  · change (pre.regs.get .r15).toNat = _
    rw [registers, Regs.get_set_same, BitVec.toNat_sub]
    have room := (s.regs.get .r15).isLt
    change 64 ≤ (s.regs.get .r15).toNat at full
    change (2 ^ 64 - 64 + (s.regs.get .r15).toNat) % 2 ^ 64 = (s.regs.get .r15).toNat - 64
    rw [show 2 ^ 64 - 64 + (s.regs.get .r15).toNat = (s.regs.get .r15).toNat - 64 + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · intro r h13 h14 h15
    change pre.regs.get r = _
    rw [registers, Regs.get_set_ne _ _ _ _ h15.symm, Regs.get_set_ne _ _ _ _ h14.symm,
      Regs.get_set_ne _ _ _ _ h13.symm]

end Crypto.ChaCha20.X86_64
