import Proofs.KzgFrMul.MultiplyAccumulate
import Proofs.KzgFrMul.X86Code
import Proofs.X86_64.UnsignedMultiply
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.Kzg.FrMul.X86_64

open X86
open Crypto.X86_64 (mulOperand step_multiply)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305 (Word mulWords addWord addWord_value)
open Crypto.Poly1305.X86_64 (step_mov step_add_operand step_adc_operand add_carry adc_carry loadWord load_word_effect)

private def add (dst src : GPR) : Instr := ⟨.bin .add .q (.reg dst) (.reg src), 3⟩
private def adc (dst : GPR) : Instr := ⟨.bin .adc .q (.reg dst) (.imm 0), 4⟩
private def mov (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩

def multiplyDigit : Instr := mulOperand (.reg .rcx) 3

def addLimb (acc : GPR) : List Instr :=
  [multiplyDigit, add .rax .rbp, adc .rdx, add acc .rax, adc .rdx, mov .rbp .rdx]

def correctionLimb (source dest : GPR) : List Instr :=
  [multiplyDigit, add .rax .rbp, adc .rdx, add .rax source, adc .rdx, mov dest .rax, mov .rbp .rdx]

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
    (known : acc ∈ ([.r9, .r10, .r11] : List GPR)) :
    let out := execute (addLimb acc) s
    let answer := multiplyAccumulate (s.regs.get .rax) (s.regs.get .rcx) (s.regs.get .rbp) (s.regs.get acc)
    out.regs.get acc = answer.1 ∧ out.regs.get .rbp = answer.2 ∧
      out.regs.get .rcx = s.regs.get .rcx ∧ out.mem = s.mem ∧ out.ms = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl <;>
    simp (config := {decide := true}) [addLimb, execute, register_multiply, add, adc, mov,
      step_add_operand, step_adc_operand, step_mov, live, multiplyAccumulate, add_carry, adc_carry,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
      Op.lockIllegal, Operand.locked, Cpu.stopped,
      Operand.isMem, wellFormed2, Value.writeView, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, addWord_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem correction_limb_effect (s : Cpu) (live : s.ms = none) (dest source : GPR)
    (known : (dest, source) ∈ ([(.r8, .r9), (.r9, .r10), (.r10, .r11)] : List (GPR × GPR))) :
    let out := execute (correctionLimb source dest) s
    let answer := multiplyAccumulate (s.regs.get .rax) (s.regs.get .rcx) (s.regs.get .rbp) (s.regs.get source)
    out.regs.get dest = answer.1 ∧ out.regs.get .rbp = answer.2 ∧
      out.regs.get .rcx = s.regs.get .rcx ∧ out.mem = s.mem ∧ out.ms = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at known
  rcases known with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (config := {decide := true}) [correctionLimb, execute, register_multiply, add, adc, mov,
      step_add_operand, step_adc_operand, step_mov, live, multiplyAccumulate, add_carry, adc_carry,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
      Op.lockIllegal, Operand.locked, Cpu.stopped,
      Operand.isMem, wellFormed2, Value.writeView, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, addWord_comm]

def clear (r : GPR) : Instr := ⟨.bin .xor .d (.reg r) (.reg r), 3⟩

def digitPrefix (off : Word) (width : Nat) : List Instr :=
  [clear .r13, loadWord .rcx .rbx off width]

def firstLimb : List Instr := [multiplyDigit, add .r8 .rax, adc .rdx, mov .rbp .rdx]

def lastProductLimb : List Instr :=
  [multiplyDigit, add .rax .rbp, adc .rdx, add .r11 .rax, adc .rdx, add .r12 .rdx, adc .r13]

def productCode (off : Word) (width : Nat) : List Instr := digitPrefix off width ++
  [loadWord .rax .rsi 0 3] ++ firstLimb ++
  [loadWord .rax .rsi 8 4] ++ addLimb .r9 ++
  [loadWord .rax .rsi 16 4] ++ addLimb .r10 ++
  [loadWord .rax .rsi 24 4] ++ lastProductLimb

set_option maxRecDepth 16000 in
theorem exact_product_chunks :
    ((x86Instructions.drop 11).take 29).mapM decodeChunk = some (productCode 0 3) ∧
    ((x86Instructions.drop 74).take 29).mapM decodeChunk = some (productCode 8 4) ∧
    ((x86Instructions.drop 137).take 29).mapM decodeChunk = some (productCode 16 4) ∧
    ((x86Instructions.drop 200).take 29).mapM decodeChunk = some (productCode 24 4) := by
  decide +kernel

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
  simp (config := {decide := true}) [firstLimb, execute, register_multiply, add, adc, mov,
    step_add_operand, step_adc_operand, step_mov, live, multiplyAccumulate, addWord_zero, zero_addWord,
    add_carry, adc_carry, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg,
    Cpu.setRip, Cpu.setMdPair, Cpu.undefBit, Op.lockIllegal, Operand.locked, Cpu.stopped,
    Operand.isMem, wellFormed2, Value.writeView, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne,
    addWord_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem last_limb_effect (s : Cpu) (live : s.ms = none) :
    let out := execute lastProductLimb s
    let answer := multiplyAccumulate (s.regs.get .rax) (s.regs.get .rcx) (s.regs.get .rbp) (s.regs.get .r11)
    let carry := addWord (s.regs.get .r12) answer.2 false
    out.regs.get .r11 = answer.1 ∧ out.regs.get .r12 = carry.1 ∧
      out.regs.get .r13 = (addWord (s.regs.get .r13) 0 carry.2).1 ∧
      out.regs.get .rcx = s.regs.get .rcx ∧ out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [lastProductLimb, execute, register_multiply, add, adc, mov,
    step_add_operand, step_adc_operand, step_mov, live, multiplyAccumulate, add_carry, adc_carry,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair,
    Cpu.undefBit, Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2,
    Value.writeView, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, addWord_comm]

theorem clear_effect (s : Cpu) (r : GPR) (live : s.ms = none) :
    X86.step (clear r) s =
      { s with
        regs := s.regs.set r 0#64
        rip := s.rip + 3#64
        flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } := by
  rw [clear, step_xor_reg_reg _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]

def limbWords (s : Cpu) : List Word := [.r8, .r9, .r10, .r11, .r12].map s.regs.get

def productWords (a0 a1 a2 a3 digit : Word) (s : Cpu) : List Word :=
  let limbs := multiplyLimbs [a0, a1, a2, a3] [s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11]
    digit 0#64
  let upper := addWord (s.regs.get .r12) limbs.2 false
  limbs.1 ++ [upper.1, BitVec.ofNat 64 upper.2.toNat]

theorem productWords_value (a0 a1 a2 a3 digit : Word) (s : Cpu) :
    pack (productWords a0 a1 a2 a3 digit s) = pack [a0, a1, a2, a3] * digit.toNat + pack (limbWords s) := by
  let left := [a0, a1, a2, a3]
  let low := [s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11]
  let limbs := multiplyLimbs left low digit 0#64
  let upper := addWord (s.regs.get .r12) limbs.2 false
  have value := multiplyLimbs_value left low digit 0#64 (by rfl)
  have length : limbs.1.length = 4 := multiplyLimbs_length left low digit 0#64 (by rfl)
  have final := addWord_value (s.regs.get .r12) limbs.2 false
  have digitNat : (BitVec.ofNat 64 upper.2.toNat).toNat = upper.2.toNat := by
    have small : upper.2.toNat < 2 ^ 64 := by cases upper.2 <;> decide
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have shape : limbWords s = low ++ [s.regs.get .r12] := rfl
  change pack (limbs.1 ++ [upper.1, BitVec.ofNat 64 upper.2.toNat]) = _
  rw [pack_append, length, shape, pack_append]
  change pack limbs.1 + radix * pack [upper.1, BitVec.ofNat 64 upper.2.toNat] =
    pack left * digit.toNat + (pack low + radix * pack [s.regs.get .r12])
  simp only [pack, Nat.mul_zero, Nat.add_zero, digitNat]
  change pack limbs.1 + radix * limbs.2.toNat = pack left * digit.toNat + pack low + 0 at value
  change upper.1.toNat + wordRadix * upper.2.toNat = (s.regs.get .r12).toNat + limbs.2.toNat + 0 at final
  norm_num [radix, wordRadix] at value final ⊢
  omega

def topPlusOne (s : Cpu) : List Word := limbWords s ++ [s.regs.get .r13]

def inputWord (s : Cpu) (r : GPR) (off : Word) := s.mem.readSize .q (s.regs.get r + off)

theorem digit_prefix_effect (s : Cpu) (off : Word) (width : Nat) (live : s.ms = none) :
    let out := execute (digitPrefix off width) s
    out.regs = (s.regs.set .r13 0#64).set .rcx (inputWord s .rbx off) ∧
      out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [digitPrefix, execute, clear_effect, load_word_effect,
    inputWord, Regs.get_set_ne, live]

open Crypto.ChaCha20.X86_64 (relative)

def ripOperand (start inBlock poolOffset : Nat) : Operand :=
  .mem (relative (BitVec.ofNat 64 (x86ModulusOffset + poolOffset - (start + inBlock))))

def correctionFactor (start : Nat) : List Instr :=
  [mov .rcx .r8, ⟨.imulr .q .rcx (ripOperand start 11 32) none, 8⟩]

def readPool (start inBlock poolOffset : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (ripOperand start inBlock poolOffset), 7⟩

def correctionLast : List Instr :=
  [multiplyDigit, add .rax .rbp, adc .rdx, add .rax .r11, adc .rdx, mov .r10 .rax,
    mov .r11 .r12, add .r11 .rdx, adc .r13, mov .r12 .r13]

def correctionCode (start : Nat) : List Instr := correctionFactor start ++
  [readPool start 18 0] ++ firstLimb ++ [readPool start 38 8] ++ correctionLimb .r9 .r8 ++
  [readPool start 68 16] ++ correctionLimb .r10 .r9 ++ [readPool start 98 24] ++ correctionLast

set_option maxRecDepth 16000 in
theorem exact_correction_chunks :
    ((x86Instructions.drop 40).take 34).mapM decodeChunk = some (correctionCode 123) ∧
    ((x86Instructions.drop 103).take 34).mapM decodeChunk = some (correctionCode 353) ∧
    ((x86Instructions.drop 166).take 34).mapM decodeChunk = some (correctionCode 583) ∧
    ((x86Instructions.drop 229).take 34).mapM decodeChunk = some (correctionCode 813) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem last_correction_effect (s : Cpu) (live : s.ms = none) :
    let out := execute correctionLast s
    let result := multiplyAccumulate (s.regs.get .rax) (s.regs.get .rcx) (s.regs.get .rbp) (s.regs.get .r11)
    let upper := addWord (s.regs.get .r12) result.2 false
    out.regs.get .r10 = result.1 ∧ out.regs.get .r11 = upper.1 ∧
      out.regs.get .r12 = (addWord (s.regs.get .r13) 0#64 upper.2).1 ∧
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
    (known : acc ∈ ([.r9, .r10, .r11] : List GPR)) (untouched : cold ∉ writesLimb acc) :
    (execute (addLimb acc) s).regs.get cold = s.regs.get cold := by
  simp only [writesLimb, List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
  obtain ⟨na, nd, np, nr⟩ := untouched
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl <;>
    simp (config := {decide := true}) [addLimb, execute, register_multiply, add, adc, mov,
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
  simp (config := {decide := true}) [firstLimb, execute, register_multiply, add, adc, mov,
    step_add_operand, step_adc_operand, step_mov, live, add_carry, adc_carry, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
    Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2, Value.writeView,
    Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, na, nd, np, nr, Ne.symm na, Ne.symm nd,
    Ne.symm np, Ne.symm nr]

set_option maxRecDepth 12000 in
theorem last_preserved (s : Cpu) (live : s.ms = none) (cold : GPR)
    (untouched : cold ∉ [.rax, .rdx, .r11, .r12, .r13]) :
    (execute lastProductLimb s).regs.get cold = s.regs.get cold := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
  obtain ⟨na, nd, n11, n12, n13⟩ := untouched
  simp (config := {decide := true}) [lastProductLimb, execute, register_multiply, add, adc,
    step_add_operand, step_adc_operand, live, add_carry, adc_carry, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit, Op.lockIllegal,
    Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2, Value.writeView, Value.trunc_q,
    Regs.get_set_same, Regs.get_set_ne, na, nd, n11, n12, n13, Ne.symm na, Ne.symm nd, Ne.symm n11,
    Ne.symm n12, Ne.symm n13]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem correction_limb_frame (s : Cpu) (live : s.ms = none) (dest source : GPR)
    (known : (dest, source) ∈ ([(.r8, .r9), (.r9, .r10), (.r10, .r11)] : List (GPR × GPR))) :
    let out := execute (correctionLimb source dest) s
    out.rip = s.rip + 23#64 ∧ ∀ r ∉ writesLimb dest, out.regs.get r = s.regs.get r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at known
  rcases known with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (config := {decide := true}) [correctionLimb, execute, register_multiply, add, adc, mov,
      step_add_operand, step_adc_operand, step_mov, live, add_carry, adc_carry, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
      Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2, Value.writeView,
      Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, writesLimb]
  all_goals intro r na nd np nr
  all_goals simp [Regs.get_set_ne, na, nd, np, nr, Ne.symm na, Ne.symm nd, Ne.symm np, Ne.symm nr]

set_option maxRecDepth 12000 in
theorem first_pc (s : Cpu) (live : s.ms = none) : (execute firstLimb s).rip = s.rip + 13#64 := by
  simp (config := {decide := true}) [firstLimb, execute, register_multiply, add, adc, mov,
    step_add_operand, step_adc_operand, step_mov, live, add_carry, adc_carry, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
    Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2, Value.writeView,
    Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

set_option maxRecDepth 12000 in
theorem middle_product_pc (s : Cpu) (live : s.ms = none) (acc : GPR)
    (known : acc ∈ ([.r9, .r10, .r11] : List GPR)) :
    (execute (addLimb acc) s).rip = s.rip + 20#64 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl <;>
    simp (config := {decide := true}) [addLimb, execute, register_multiply, add, adc, mov,
      step_add_operand, step_adc_operand, step_mov, live, add_carry, adc_carry, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
      Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2, Value.writeView,
      Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

set_option maxRecDepth 12000 in
theorem last_product_pc (s : Cpu) (live : s.ms = none) : (execute lastProductLimb s).rip = s.rip + 24#64 := by
  simp (config := {decide := true}) [lastProductLimb, execute, register_multiply, add, adc, mov,
    step_add_operand, step_adc_operand, step_mov, live, add_carry, adc_carry, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit,
    Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2, Value.writeView,
    Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

theorem digit_prefix_pc (s : Cpu) (off : Word) (width : Nat) (live : s.ms = none) :
    (execute (digitPrefix off width) s).rip = s.rip + (3#64 + BitVec.ofNat 64 width) := by
  let cleared := X86.step (clear .r13) s
  have clearedLive : cleared.ms = none := (congrArg Cpu.ms (clear_effect s .r13 live)).trans live
  have clearedPc : cleared.rip = s.rip + 3#64 := congrArg Cpu.rip (clear_effect s .r13 live)
  have loadedPc : (X86.step (loadWord .rcx .rbx off width) cleared).rip = cleared.rip + BitVec.ofNat 64 width :=
    congrArg Cpu.rip (load_word_effect cleared .rcx .rbx off width clearedLive)
  change (X86.step (loadWord .rcx .rbx off width) cleared).rip = _
  rw [loadedPc, clearedPc, BitVec.add_assoc]

def lastCorrectionClobbers : List GPR := [.rax, .rdx, .r10, .r11, .r12, .r13]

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

end Crypto.Kzg.FrMul.X86_64
