import Proofs.X25519MulA24.X86Program
import Proofs.X25519MulA24.Limbs
import Proofs.Poly1305.Multiply

namespace Crypto.X25519.MulA24.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Add (Word Words addLimbs)
open Crypto.X25519.Add.X86_64 (resultWords memoryWords foldLow foldWords)
open Crypto.Poly1305 (mulWords mulLow addWord addWord_result addWord_add radix)
open Crypto.Poly1305.X86_64 (load_word_effect step_mov step_add_operand step_adc_operand add_carry adc_carry)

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

private theorem signed_low_product (a b : Word) : (Value.imulPair .q a b).1 = a * b := by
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

private theorem step_factor (s : Cpu) (live : s.ms = none) :
    step factorMove s = (s.setReg .d .rcx 121665#64).setRip (s.rip + 5#64) := by
  simp [factorMove, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand]
  rfl

private theorem step_umul (s : Cpu) (live : s.ms = none) :
    step umul s =
      let a := s.regs.get .rax
      let b := s.regs.get .rcx
      let (p, h) := mulWords a b
      let (sf, t) := s.undefBit
      let (zf, t) := t.undefBit
      let (af, t) := t.undefBit
      let (pf, t) := t.undefBit
      ((t.setFlags (Flags.mulFlags (Value.mulOverflow .q a b) sf zf af pf s.flags)).setMdPair .q p h).setRip (s.rip + 3#64) := by
  simp [umul, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, unsigned_product, Cpu.undefBit]

theorem step_multiply_top (s : Cpu) (live : s.ms = none) :
    step multiplyTop s =
      let a := s.regs.get .rdx
      let (sf, t) := s.undefBit
      let (zf, t) := t.undefBit
      let (af, t) := t.undefBit
      let (pf, t) := t.undefBit
      ((t.setFlags (Flags.mulFlags (Value.imulOverflow .q a 38#64) sf zf af pf s.flags)).setReg .q .rax
        (a * 38#64)).setRip (s.rip + 4#64) := by
  simp (config := {decide := true}) [multiplyTop, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.getReg, signed_low_product, imulrEncodable, Cpu.undefBit]

private theorem addWord_comm (a b : Word) (c : Bool) : addWord a b c = addWord b a c := by
  simp [addWord, Nat.add_comm]

private theorem factorTrunc : Value.trunc .d 121665#64 = 121665#64 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
theorem scale_effect (s : Cpu) (live : s.ms = none) :
    let out := execute scale s
    (resultWords out, out.regs.get .rdx) = scaleLimbs (memoryWords s (s.regs.get .rsi)) ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.mem = s.mem ∧ out.ms = none := by
  simp only [scaleLimbs, scaleWord_zero]
  simp (config := {decide := true}) [scale, firstProduct, middleProduct, highProduct, execute, mov, add, adcHigh,
    step_factor, step_umul, load_word_effect, step_mov, step_add_operand, step_adc_operand, live,
    Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Cpu.setMdPair, Value.writeView,
    Regs.get_set_ne, Regs.get_set_same, resultWords, memoryWords, factorTrunc,
    scaleWord, addWord_result, add_carry, adc_carry, addWord_comm, BitVec.add_comm, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem first_fold_effect (s : Cpu) (live : s.ms = none) :
    let out := execute (multiplyTop :: foldWords) s
    (resultWords out, out.flags.cf) = reduceWide (resultWords s, s.regs.get .rdx) ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [foldWords, foldLow, execute, step_multiply_top, step_add_operand,
    step_adc_operand, live, add_carry, adc_carry, Cpu.readOperand, Cpu.getReg, Cpu.setFlags,
    Cpu.setReg, Cpu.undefBit, Cpu.setRip, Value.writeView, Regs.get_set_same, Regs.get_set_ne,
    resultWords, reduceWide, addLimbs]

end Crypto.X25519.MulA24.X86_64
