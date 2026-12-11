import Proofs.X25519MulStandard.X86Columns
import Proofs.X25519Mul.ScaleReduction
import Proofs.X25519MulA24.X86Arithmetic
import Proofs.X25519Add.X86Serial
import Proofs.Poly1305.X86BlockTail
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.X25519.Mul.Standard.X86_64


open X86
open Crypto.X86_64 (mulOperand step_multiply)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X25519.Add (Word Words addLimbs addLastCarry38 mask38)
open Crypto.X25519.Add.X86_64 (memoryWords capture_mask)
open Crypto.Poly1305 (mulWords addWord addWord_add addWord_result)
open Crypto.Poly1305.X86_64 (execute_append load_word_effect move_effect step_add_operand
  step_adc_operand add_carry adc_carry)
open Crypto.X25519.MulA24.X86_64 (step_multiply_top mov add adcHigh)

def outputWords (s : Cpu) : Words :=
  ⟨s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .rcx⟩

def wideRegisters (s : Cpu) : Words × Word := (outputWords s, s.regs.get .rdx)

structure ReductionFrame (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp
  target : t.regs.get .rdi = s.regs.get .rdi
  memory : t.mem = s.mem
  live : t.ms = none

theorem ReductionFrame.trans {s t u : Cpu} (st : ReductionFrame s t) (tu : ReductionFrame t u) :
    ReductionFrame s u := ⟨tu.stack.trans st.stack, tu.target.trans st.target,
      tu.memory.trans st.memory, tu.live⟩

theorem step_reg_multiply (s : Cpu) (live : s.ms = none) :
    step regMultiply s =
      let a := s.regs.get .rax
      let b := s.regs.get .r11
      let (p, h) := mulWords a b
      let (sf, t) := s.undefBit
      let (zf, t) := t.undefBit
      let (af, t) := t.undefBit
      let (pf, t) := t.undefBit
      ((t.setFlags (Flags.mulFlags (Value.mulOverflow .q a b) sf zf af pf s.flags)).setMdPair
        .q p h).setRip (s.rip + 3#64) := by
  simpa only [mulOperand, regMultiply, Cpu.readOperand, Cpu.getReg, Value.trunc_q] using
    step_multiply s (.reg .r11) 3 live (by rfl)

private theorem step_factor (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .r11) (.imm 38), 6⟩ s = (s.setReg .d .r11 38#64).setRip (s.rip + 6#64) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand]
  rfl

private theorem addWord_comm (a b : Word) (c : Bool) : addWord a b c = addWord b a c := by
  simp [addWord, Nat.add_comm]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
theorem scale_effect (s : Cpu) (live : s.ms = none) :
    let t := execute scaledHigh s
    wideRegisters t = scale38Limbs (memoryWords s (s.regs.get .rsp + 32)) ∧ ReductionFrame s t := by
  have trunc38 : Value.trunc .d 38#64 = 38#64 := by decide
  simp only [scale38Limbs, scale38Word_zero]
  simp only [scaledHigh, middlePartial, execute, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  rw [step_factor s live]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [mov, add, adcHigh,
      step_reg_multiply, load_word_effect, step_add_operand, step_adc_operand,
      Crypto.Poly1305.X86_64.step_mov, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Cpu.setMdPair, Value.writeView, Regs.get_set_ne, Regs.get_set_same, outputWords, wideRegisters,
      memoryWords, trunc38, scale38Word, addWord_result, add_carry, adc_carry, addWord_comm,
      BitVec.add_comm, BitVec.add_assoc]
  all_goals
    have a8 : 8#64 + (32#64 + s.regs.get .rsp) = 40#64 + s.regs.get .rsp := by
      rw [← BitVec.add_assoc]
      rfl
    have a16 : 16#64 + (32#64 + s.regs.get .rsp) = 48#64 + s.regs.get .rsp := by
      rw [← BitVec.add_assoc]
      rfl
    have a24 : 24#64 + (32#64 + s.regs.get .rsp) = 56#64 + s.regs.get .rsp := by
      rw [← BitVec.add_assoc]
      rfl
    simp [a8, a16, a24]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem low_effect (s : Cpu) (live : s.ms = none) :
    let data := addLimbs (outputWords s) (memoryWords s (s.regs.get .rsp))
    let t := execute addLow s
    wideRegisters t = (data.1, s.regs.get .rdx + BitVec.ofNat 64 data.2.toNat) ∧ ReductionFrame s t := by
  have last (a : Word) (c : Bool) : (addWord a 0#64 c).1 = a + BitVec.ofNat 64 c.toNat := by
    rw [addWord_result]
    exact congrArg (fun v => v + BitVec.ofNat 64 c.toNat) (BitVec.add_zero _)
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [addLow, adcHigh, execute, step_add_operand, step_adc_operand, live,
      add_carry, adc_carry, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, fromReg,
      Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView, Regs.get_set_same, Regs.get_set_ne,
      BitVec.add_comm, outputWords, wideRegisters, memoryWords, addLimbs, last]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem top_effect (s : Cpu) (live : s.ms = none) :
    let t := execute foldTop s
    (outputWords t, t.flags.cf) = Crypto.X25519.MulA24.reduceWide (wideRegisters s) ∧ ReductionFrame s t := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [foldTop, adcZero, Crypto.X25519.Add.X86_64.foldLow,
      execute, step_multiply_top, step_add_operand, step_adc_operand, live, add_carry, adc_carry,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.undefBit, Cpu.setRip, Value.writeView,
      Regs.get_set_same, Regs.get_set_ne, outputWords, wideRegisters, Crypto.X25519.MulA24.reduceWide, addLimbs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem last_effect (s : Cpu) (live : s.ms = none) :
    let t := execute foldLast s
    outputWords t = addLastCarry38 (outputWords s, s.flags.cf) ∧ ReductionFrame s t := by
  let masked := execute [Crypto.X25519.Add.X86_64.captureCarry, Crypto.X25519.Add.X86_64.restrictCarry] s
  obtain ⟨bit, target, lo, ml, mh, _, mem, active, _⟩ := capture_mask s live
  have preserved (r : GPR) (other : r ≠ .rax) : masked.regs.get r = s.regs.get r := by
    have first := step_sbb_reg_op (s := s) (len := 3) .q .rax false (.reg .rax) live (by rfl)
    have firstLive : (step Crypto.X25519.Add.X86_64.captureCarry s).ms = none := by
      rw [Crypto.X25519.Add.X86_64.captureCarry, first]
      exact live
    have second := step_and_reg_op (s := step Crypto.X25519.Add.X86_64.captureCarry s)
      (len := 3) .d .rax false (.imm 38#64) firstLive (by rfl)
    change (step Crypto.X25519.Add.X86_64.restrictCarry (step Crypto.X25519.Add.X86_64.captureCarry s)).regs.get r = _
    rw [Crypto.X25519.Add.X86_64.restrictCarry, second, Regs.get_set_ne _ _ _ _ (Ne.symm other),
      Crypto.X25519.Add.X86_64.captureCarry, first, Regs.get_set_ne _ _ _ _ (Ne.symm other)]
  change masked.regs.get .rax = mask38 s.flags.cf at bit
  change masked.regs.get .rdi = _ at target
  change masked.regs.get .r8 = _ at lo
  change masked.regs.get .r9 = _ at ml
  change masked.regs.get .r10 = _ at mh
  change masked.mem = _ at mem
  change masked.ms = none at active
  have hi := preserved .rcx (by decide)
  have stack := preserved .rsp (by decide)
  rw [show foldLast = [Crypto.X25519.Add.X86_64.captureCarry, Crypto.X25519.Add.X86_64.restrictCarry] ++
    [Crypto.X25519.Add.X86_64.foldLow] from rfl, execute_append]
  change outputWords (execute [Crypto.X25519.Add.X86_64.foldLow] masked) = _ ∧ _
  change outputWords (step Crypto.X25519.Add.X86_64.foldLow masked) = _ ∧
    ReductionFrame s (step Crypto.X25519.Add.X86_64.foldLow masked)
  rw [Crypto.X25519.Add.X86_64.foldLow, step_add_operand _ _ _ _ active (by rfl)]
  refine ⟨?_, ⟨?_, ?_, mem, active⟩⟩
  · simp (config := {decide := true}) [Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg,
      Cpu.setRip, Value.writeView, Regs.get_set_same, Regs.get_set_ne, lo, ml, mh, hi, bit,
      outputWords, addLastCarry38, addWord_add]
  · simpa (config := {decide := true}) [Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get_set_ne] using stack
  · simpa (config := {decide := true}) [Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get_set_ne] using target

end Crypto.X25519.Mul.Standard.X86_64
