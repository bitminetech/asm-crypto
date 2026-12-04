import Proofs.KzgFrMul.MultiplyAccumulate
import Proofs.BlsFpMul.X86Code
import Proofs.X86_64.UnsignedMultiply
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.BlsFpMul.X86_64

open X86
open Crypto.X86_64 (mulOperand step_multiply)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305 (Word mulWords addWord addWord_value)
open Crypto.Poly1305.X86_64 (step_mov step_add_operand step_adc_operand add_carry adc_carry loadWord load_word_effect)

open Crypto.Kzg.FrMul (multiplyAccumulate)
open Crypto.Kzg.FrMul.X86_64 (multiplyDigit addLimb correctionLimb firstLimb clear clear_effect)

private theorem limb_code (r : GPR) :
    addLimb r = [multiplyDigit, add .rax .rbp, adc .rdx, add r .rax, adc .rdx, mov .rbp .rdx] := rfl

private theorem correction_code (source dest : GPR) :
    correctionLimb source dest = [multiplyDigit, add .rax .rbp, adc .rdx, add .rax source,
      adc .rdx, mov dest .rax, mov .rbp .rdx] := rfl

private theorem first_code :
    firstLimb = [multiplyDigit, add .r8 .rax, adc .rdx, mov .rbp .rdx] := rfl

private theorem register_multiply (s : Cpu) (live : s.ms = none) :
    X86.step multiplyDigit s =
      let a := s.regs.get .rax
      let b := s.regs.get .rcx
      let (p, h) := mulWords a b
      let (sf, t) := s.undefBit
      let (zf, t) := t.undefBit
      let (af, t) := t.undefBit
      let (pf, t) := t.undefBit
      ((t.setFlags (Flags.mulFlags (Value.mulOverflow .q a b) sf zf af pf s.flags)).setMdPair
        .q p h).setRip (s.rip + 3#64) := by
  simpa only [mulOperand, multiplyDigit, Cpu.readOperand, Cpu.getReg, Value.trunc_q] using
    step_multiply s (.reg .rcx) 3 live (by rfl)

private theorem addWord_comm (a b : Word) (carry : Bool) : addWord a b carry = addWord b a carry := by
  simp [addWord, Nat.add_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem add_limb_effect (s : Cpu) (live : s.ms = none) (acc : GPR)
    (known : acc ∈ ([.r9, .r10, .r11, .r12, .r13] : List GPR)) :
    let out := execute (addLimb acc) s
    let answer := multiplyAccumulate (s.regs.get .rax) (s.regs.get .rcx) (s.regs.get .rbp) (s.regs.get acc)
    out.regs.get acc = answer.1 ∧ out.regs.get .rbp = answer.2 ∧
      out.regs.get .rcx = s.regs.get .rcx ∧ out.mem = s.mem ∧ out.ms = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [limb_code, execute, register_multiply, add, adc, mov,
      step_add_operand, step_adc_operand, step_mov, live, multiplyAccumulate, add_carry, adc_carry,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
      Op.lockIllegal, Operand.locked, Cpu.stopped,
      Operand.isMem, wellFormed2, Value.writeView, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, addWord_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem correction_limb_effect (s : Cpu) (live : s.ms = none) (dest source : GPR)
    (known : (dest, source) ∈ ([(.r8, .r9), (.r9, .r10), (.r10, .r11), (.r11, .r12), (.r12, .r13)] : List (GPR × GPR))) :
    let out := execute (correctionLimb source dest) s
    let answer := multiplyAccumulate (s.regs.get .rax) (s.regs.get .rcx) (s.regs.get .rbp) (s.regs.get source)
    out.regs.get dest = answer.1 ∧ out.regs.get .rbp = answer.2 ∧
      out.regs.get .rcx = s.regs.get .rcx ∧ out.mem = s.mem ∧ out.ms = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at known
  rcases known with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (config := {decide := true}) [correction_code, execute, register_multiply, add, adc, mov,
      step_add_operand, step_adc_operand, step_mov, live, multiplyAccumulate, add_carry, adc_carry,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
      Op.lockIllegal, Operand.locked, Cpu.stopped,
      Operand.isMem, wellFormed2, Value.writeView, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, addWord_comm]

private theorem addWord_zero (a : Word) : addWord a 0#64 false = (a, false) := by
  have bound : a.toNat < Crypto.Poly1305.radix := a.isLt
  simp [addWord, Nat.not_le_of_gt bound]

private theorem zero_addWord (a : Word) : addWord 0#64 a false = (a, false) :=
  (addWord_comm 0#64 a false).trans (addWord_zero a)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem first_limb_effect (s : Cpu) (live : s.ms = none) :
    let out := execute firstLimb s
    let answer := multiplyAccumulate (s.regs.get .rax) (s.regs.get .rcx) 0 (s.regs.get .r8)
    out.regs.get .r8 = answer.1 ∧ out.regs.get .rbp = answer.2 ∧
      out.regs.get .rcx = s.regs.get .rcx ∧ out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [first_code, execute, register_multiply, add, adc, mov,
    step_add_operand, step_adc_operand, step_mov, live, multiplyAccumulate, addWord_zero, zero_addWord,
    add_carry, adc_carry, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg,
    Cpu.setRip, Cpu.setMdPair, Cpu.undefBit, Op.lockIllegal, Operand.locked, Cpu.stopped,
    Operand.isMem, wellFormed2, Value.writeView, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne,
    addWord_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem last_limb_effect (s : Cpu) (live : s.ms = none) :
    let out := execute lastProduct s
    let answer := multiplyAccumulate (s.regs.get .rax) (s.regs.get .rcx) (s.regs.get .rbp) (s.regs.get .r13)
    let carry := addWord (s.regs.get .r14) answer.2 false
    out.regs.get .r13 = answer.1 ∧ out.regs.get .r14 = carry.1 ∧
      out.regs.get .r15 = (addWord (s.regs.get .r15) 0 carry.2).1 ∧
      out.regs.get .rcx = s.regs.get .rcx ∧ out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [lastProduct, execute, register_multiply, add, adc, mov,
    step_add_operand, step_adc_operand, step_mov, live, multiplyAccumulate, add_carry, adc_carry,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair,
    Cpu.undefBit, Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2,
    Value.writeView, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, addWord_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem last_correction_effect (s : Cpu) (live : s.ms = none) :
    let out := execute correctionLast s
    let result := multiplyAccumulate (s.regs.get .rax) (s.regs.get .rcx) (s.regs.get .rbp) (s.regs.get .r13)
    let upper := addWord (s.regs.get .r14) result.2 false
    out.regs.get .r12 = result.1 ∧ out.regs.get .r13 = upper.1 ∧
      out.regs.get .r14 = (addWord (s.regs.get .r15) 0#64 upper.2).1 ∧
      out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [correctionLast, execute, register_multiply, add, adc, mov,
    step_add_operand, step_adc_operand, step_mov, live, multiplyAccumulate, add_carry, adc_carry,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair,
    Cpu.undefBit, Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2, Value.writeView,
    Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, addWord_comm]

def writesLimb (dst : GPR) : List GPR := [.rax, .rdx, .rbp, dst]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem limb_preserved (s : Cpu) (live : s.ms = none) (acc cold : GPR)
    (known : acc ∈ ([.r9, .r10, .r11, .r12, .r13] : List GPR)) (untouched : cold ∉ writesLimb acc) :
    (execute (addLimb acc) s).regs.get cold = s.regs.get cold := by
  simp only [writesLimb, List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
  obtain ⟨na, nd, np, nr⟩ := untouched
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [limb_code, execute, register_multiply, add, adc, mov,
      step_add_operand, step_adc_operand, step_mov, live, add_carry, adc_carry, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
      Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2, Value.writeView,
      Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, na, nd, np, nr, Ne.symm na, Ne.symm nd,
      Ne.symm np, Ne.symm nr]

set_option maxRecDepth 12000 in
theorem first_preserved (s : Cpu) (live : s.ms = none) (cold : GPR)
    (untouched : cold ∉ writesLimb .r8) : (execute firstLimb s).regs.get cold = s.regs.get cold := by
  simp only [writesLimb, List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
  obtain ⟨na, nd, np, nr⟩ := untouched
  simp (config := {decide := true}) [first_code, execute, register_multiply, add, adc, mov,
    step_add_operand, step_adc_operand, step_mov, live, add_carry, adc_carry, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
    Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2, Value.writeView,
    Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, na, nd, np, nr, Ne.symm na, Ne.symm nd,
    Ne.symm np, Ne.symm nr]

set_option maxRecDepth 12000 in
theorem last_preserved (s : Cpu) (live : s.ms = none) (cold : GPR)
    (untouched : cold ∉ [.rax, .rdx, .r13, .r14, .r15]) :
    (execute lastProduct s).regs.get cold = s.regs.get cold := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
  obtain ⟨na, nd, n11, n12, n13⟩ := untouched
  simp (config := {decide := true}) [lastProduct, execute, register_multiply, add, adc,
    step_add_operand, step_adc_operand, live, add_carry, adc_carry, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit, Op.lockIllegal,
    Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2, Value.writeView, Value.trunc_q,
    Regs.get_set_same, Regs.get_set_ne, na, nd, n11, n12, n13, Ne.symm na, Ne.symm nd, Ne.symm n11,
    Ne.symm n12, Ne.symm n13]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem correction_limb_frame (s : Cpu) (live : s.ms = none) (dest source : GPR)
    (known : (dest, source) ∈ ([(.r8, .r9), (.r9, .r10), (.r10, .r11), (.r11, .r12), (.r12, .r13)] : List (GPR × GPR))) :
    let out := execute (correctionLimb source dest) s
    out.rip = s.rip + 23#64 ∧ ∀ r ∉ writesLimb dest, out.regs.get r = s.regs.get r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at known
  rcases known with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (config := {decide := true}) [correction_code, execute, register_multiply, add, adc, mov,
      step_add_operand, step_adc_operand, step_mov, live, add_carry, adc_carry, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
      Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2, Value.writeView,
      Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, writesLimb]
  all_goals intro r na nd np nr
  all_goals simp [Regs.get_set_ne, na, nd, np, nr, Ne.symm na, Ne.symm nd, Ne.symm np, Ne.symm nr]

set_option maxRecDepth 12000 in
theorem first_pc (s : Cpu) (live : s.ms = none) : (execute firstLimb s).rip = s.rip + 13#64 := by
  simp (config := {decide := true}) [first_code, execute, register_multiply, add, adc, mov,
    step_add_operand, step_adc_operand, step_mov, live, add_carry, adc_carry, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
    Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2, Value.writeView,
    Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

set_option maxRecDepth 12000 in
theorem middle_product_pc (s : Cpu) (live : s.ms = none) (acc : GPR)
    (known : acc ∈ ([.r9, .r10, .r11, .r12, .r13] : List GPR)) :
    (execute (addLimb acc) s).rip = s.rip + 20#64 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [limb_code, execute, register_multiply, add, adc, mov,
      step_add_operand, step_adc_operand, step_mov, live, add_carry, adc_carry, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
      Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2, Value.writeView,
      Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

set_option maxRecDepth 12000 in
theorem last_product_pc (s : Cpu) (live : s.ms = none) : (execute lastProduct s).rip = s.rip + 24#64 := by
  simp (config := {decide := true}) [lastProduct, execute, register_multiply, add, adc, mov,
    step_add_operand, step_adc_operand, step_mov, live, add_carry, adc_carry, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
    Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2, Value.writeView,
    Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

theorem digit_prefix_pc (s : Cpu) (off : Word) (width : Nat) (live : s.ms = none) :
    (execute ([clear .r15, loadWord .rcx .rbx off width]) s).rip = s.rip + (3#64 + BitVec.ofNat 64 width) := by
  let cleared := X86.step (clear .r15) s
  have clearedLive : cleared.ms = none := (congrArg Cpu.ms (clear_effect s .r15 live)).trans live
  have clearedPc : cleared.rip = s.rip + 3#64 := congrArg Cpu.rip (clear_effect s .r15 live)
  have loadedPc : (X86.step (loadWord .rcx .rbx off width) cleared).rip = cleared.rip + BitVec.ofNat 64 width :=
    congrArg Cpu.rip (load_word_effect cleared .rcx .rbx off width clearedLive)
  change (X86.step (loadWord .rcx .rbx off width) cleared).rip = _
  rw [loadedPc, clearedPc, BitVec.add_assoc]

def lastCorrectionClobbers : List GPR := [.rax, .rdx, .r12, .r13, .r14, .r15]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem correction_last_frame (s : Cpu) (live : s.ms = none) :
    let out := execute correctionLast s
    out.rip = s.rip + 33#64 ∧ ∀ r ∉ lastCorrectionClobbers, out.regs.get r = s.regs.get r := by
  have kept (r : GPR) (outside : r ∉ lastCorrectionClobbers) :
      (execute correctionLast s).regs.get r = s.regs.get r := by
    simp only [lastCorrectionClobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    obtain ⟨na, nd, n10, n11, n12, n13⟩ := outside
    simp (config := {decide := true}) [correctionLast, execute, register_multiply, add, adc, mov,
      step_add_operand, step_adc_operand, step_mov, live, add_carry, adc_carry, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
      Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2, Value.writeView,
      Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, na, nd, n10, n11, n12, n13,
      Ne.symm na, Ne.symm nd, Ne.symm n10, Ne.symm n11, Ne.symm n12, Ne.symm n13]
  refine ⟨?_, kept⟩
  simp (config := {decide := true}) [correctionLast, execute, register_multiply, add, adc, mov,
    step_add_operand, step_adc_operand, step_mov, live, add_carry, adc_carry, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
    Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2, Value.writeView,
    Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

end Crypto.BlsFpMul.X86_64
