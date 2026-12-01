import Proofs.Poly1305.X86Emit
import Proofs.Poly1305.Multiply

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

private def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
private def add (dst src : GPR) : Instr := ⟨.bin .add .q (.reg dst) (.reg src), 3⟩
private def adc (dst : GPR) (src : Operand) (len : Nat) : Instr := ⟨.bin .adc .q (.reg dst) src, len⟩
private def mul (src : GPR) : Instr := ⟨.muldiv .mul .q (.reg src), 3⟩
private def imul (dst src : GPR) : Instr := ⟨.imulr .q dst (.reg src) none, 4⟩

def blockAdd : List Instr :=
  [⟨.bin .add .q (.reg .r8) (keyOperand 0#64), 3⟩,
   adc .r9 (keyOperand 8#64) 4,
   adc .r10 (.mem (fromReg .rsp 16#64)) 5]

def blockMultiply : List Instr :=
  [move .rax .r8, mul .r11, move .r12 .rax, move .r13 .rdx,
   move .rax .r9, mul .rbp, add .r12 .rax, adc .r13 (.reg .rdx) 3,
   move .rax .r8, mul .rbx, move .r14 .rax, move .r15 .rdx,
   move .rax .r9, mul .r11, add .r14 .rax, adc .r15 (.reg .rdx) 3,
   move .rax .r10, imul .rax .rbp, add .r14 .rax, adc .r15 (.imm 0#64) 4,
   imul .r10 .r11, add .r14 .r13, adc .r15 (.imm 0#64) 4, add .r10 .r15]

def blockFold : List Instr :=
  [move .rax .r10, ⟨.bin .and .q (.reg .rax) (.imm (-4#64)), 4⟩,
   move .rdx .r10, ⟨.shift .shr .q (.reg .rdx) (.imm8 2#8), 4⟩,
   add .rax .rdx, ⟨.bin .and .q (.reg .r10) (.imm 3#64), 4⟩,
   add .r12 .rax, adc .r14 (.imm 0#64) 4, adc .r10 (.imm 0#64) 4, move .r8 .r12, move .r9 .r14]

theorem block_add_decoded :
    ((blocksInstructions.drop 29).take 3).mapM decodeChunk = some blockAdd := by decide +kernel

theorem block_product_decoded :
    ((blocksInstructions.drop 34).take 35).mapM decodeChunk = some (blockMultiply ++ blockFold) := by decide +kernel

private theorem unsigned_product (a b : Word) : Value.mulPair .q a b = mulWords a b := by
  refine Prod.ext ?_ ?_
  · apply BitVec.eq_of_toNat_eq
    simp [Value.mulPair, Value.uval, mulWords, radix, Size.bits]
  · simp [Value.mulPair, Value.uval, mulWords, radix, Size.bits]

private theorem signed_residue (a : Word) : Value.sval .q a % (18446744073709551616 : Int) = a.toNat := by
  unfold Value.sval
  have small : (a.toNat : Int) < 18446744073709551616 := by exact_mod_cast a.isLt
  simp only [Value.uval, Value.trunc_q]
  split <;> norm_num [Size.bits] <;> omega

private theorem signed_low_product (a b : Word) : (Value.imulPair .q a b).1 = mulLow a b := by
  apply BitVec.eq_of_toNat_eq
  let p := Value.sval .q a * Value.sval .q b
  let r : Int := 18446744073709551616
  have same : p % r = ((a.toNat * b.toNat) % radix : Nat) := by
    unfold p r
    rw [Int.mul_emod, signed_residue, signed_residue, ← Int.natCast_mul]
    change (↑(a.toNat * b.toNat) : Int) % (radix : Int) = _
    rw [← Int.natCast_mod]
  have nonneg : 0 ≤ p % (r * r) := Int.emod_nonneg _ (by decide)
  have inRange : (p % (r * r)).toNat % radix = a.toNat * b.toNat % radix := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mod, Int.toNat_of_nonneg nonneg]
    change p % (r * r) % r = _
    rw [Int.emod_emod_of_dvd _ (dvd_mul_right r r), same]
  change (p % (r * r)).toNat % radix % radix = _
  rw [Nat.mod_mod]
  exact inRange

private theorem step_mul (s : Cpu) (r : GPR) (live : s.ms = none) :
    step (mul r) s =
      let a := s.regs.get .rax
      let b := s.regs.get r
      let (p, h) := mulWords a b
      let (sf, t) := s.undefBit
      let (zf, t) := t.undefBit
      let (af, t) := t.undefBit
      let (pf, t) := t.undefBit
      ((t.setFlags (Flags.mulFlags (Value.mulOverflow .q a b) sf zf af pf s.flags)).setMdPair .q p h).setRip (s.rip + 3#64) := by
  simp [mul, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, unsigned_product, Cpu.undefBit]

private theorem step_imul (s : Cpu) (d r : GPR) (live : s.ms = none) :
    step (imul d r) s =
      let a := s.regs.get d
      let b := s.regs.get r
      let (sf, t) := s.undefBit
      let (zf, t) := t.undefBit
      let (af, t) := t.undefBit
      let (pf, t) := t.undefBit
      ((t.setFlags (Flags.mulFlags (Value.imulOverflow .q a b) sf zf af pf s.flags)).setReg .q d
        (mulLow a b)).setRip (s.rip + 4#64) := by
  simp (config := {decide := true}) [imul, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg,
    signed_low_product, imulrEncodable, Cpu.undefBit]

private theorem step_and_immediate (s : Cpu) (r : GPR) (v : Word) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .and .q (.reg r) (.imm v), len⟩ s =
      let x := s.regs.get r &&& v
      let (af, after) := s.undefBit
      ((after.setFlags (Flags.logic .q x af s.flags)).setReg .q r x).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem block_add (s : Cpu) (live : s.ms = none) (pad : Bool)
    (bit : (byteView s.mem).read64 (s.regs.get .rsp + 16#64) = BitVec.ofNat 64 pad.toNat) :
    let m := byteView s.mem
    let p := s.regs.get .rsi
    let out := execute blockAdd s
    let next := addBlock (s.regs.get .r8) (s.regs.get .r9) (s.regs.get .r10) (m.read64 p) (m.read64 (p + 8#64)) pad
    out.regs.get .r8 = next.1 ∧ out.regs.get .r9 = next.2.1 ∧ out.regs.get .r10 = next.2.2 ∧
      out.regs.get .r11 = s.regs.get .r11 ∧ out.regs.get .rbx = s.regs.get .rbx ∧
      out.regs.get .rbp = s.regs.get .rbp ∧ out.ms = none := by
  have padRead : s.mem.readSize .q (16#64 + s.regs.get .rsp) = BitVec.ofNat 64 pad.toNat := by
    rw [BitVec.add_comm, byteView_read64]
    exact bit
  simp (config := {decide := true}) [blockAdd, execute, adc, step_add_operand, step_adc_operand, live,
    Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.readMem,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, keyOperand, fromReg, Ea.addr, Ea.offset, BitVec.add_comm,
    addBlock, add_carry, adc_carry, padRead, Regs.get_set_same, Regs.get_set_ne, Value.writeView, ← byteView_read64]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem block_multiply (s : Cpu) (live : s.ms = none) :
    let out := execute blockMultiply s
    let product := columns (s.regs.get .r8) (s.regs.get .r9) (s.regs.get .r10)
      (s.regs.get .r11) (s.regs.get .rbx) (s.regs.get .rbp)
    out.regs.get .r12 = product.1 ∧ out.regs.get .r14 = product.2.1 ∧
      out.regs.get .r10 = product.2.2 ∧ out.ms = none := by
  simp (config := {decide := true}) [blockMultiply, execute, move, add, adc, step_mov, step_mul, step_imul,
    step_add_operand, step_adc_operand, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Cpu.setMdPair, Value.writeView,
    Regs.get_set_ne, Regs.get_set_same, columns, addPair, addWord_add, addWord_result, add_carry, adc_carry]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem block_fold (s : Cpu) (live : s.ms = none) :
    let out := execute blockFold s
    let result := foldColumn (s.regs.get .r12) (s.regs.get .r14) (s.regs.get .r10)
    out.regs.get .r8 = result.1 ∧ out.regs.get .r9 = result.2.1 ∧
      out.regs.get .r10 = result.2.2 ∧ out.ms = none := by
  simp (config := {decide := true}) [blockFold, execute, move, add, adc, live, step_mov, step_and_immediate,
    step_shr_two, step_add_operand, step_adc_operand, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Value.writeView,
    Regs.get_set_ne, Regs.get_set_same, foldColumn, addWord_add, addWord_result, add_carry, adc_carry]

theorem block_arithmetic (s : Cpu) (live : s.ms = none) (pad : Bool)
    (bit : (byteView s.mem).read64 (s.regs.get .rsp + 16#64) = BitVec.ofNat 64 pad.toNat)
    (r0 : (s.regs.get .r11).toNat < 2 ^ 60) (r1 : (s.regs.get .rbx).toNat < 2 ^ 60)
    (scale : (s.regs.get .rbp).toNat = (s.regs.get .rbx).toNat + (s.regs.get .rbx).toNat / 4)
    (bounded : accValue (s.regs.get .r8) (s.regs.get .r9) (s.regs.get .r10) < 4 * radix ^ 2 + radix) :
    let m := byteView s.mem
    let p := s.regs.get .rsi
    let out := execute (blockAdd ++ blockMultiply ++ blockFold) s
    accValue (out.regs.get .r8) (out.regs.get .r9) (out.regs.get .r10) =
      foldedStep (s.regs.get .r11).toNat (s.regs.get .rbx).toNat (accValue (s.regs.get .r8) (s.regs.get .r9) (s.regs.get .r10))
        (packWords (m.read64 p) (m.read64 (p + 8#64))) pad := by
  let first := execute blockAdd s
  let second := execute blockMultiply first
  let out := execute blockFold second
  obtain ⟨a0, a1, a2, key0, key1, scaled, live1⟩ := block_add s live pad bit
  obtain ⟨c0, c1, c2, live2⟩ := block_multiply first live1
  obtain ⟨f0, f1, f2, _⟩ := block_fold second live2
  simp only [execute, List.foldl_append]
  change accValue (out.regs.get .r8) (out.regs.get .r9) (out.regs.get .r10) = _
  rw [f0, f1, f2, c0, c1, c2, a0, a1, a2, key0, key1, scaled]
  exact foldedStep_words _ _ _ _ _ _ _ _ pad r0 r1 scale bounded

end Crypto.Poly1305.X86_64
