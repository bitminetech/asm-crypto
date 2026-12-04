import Proofs.X25519Invert.RISCV64Shift
import Reference.X25519Invert

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU)

def shiftLimb : Op := .shiftRight 6#5 6#5 18#5
def maskLimb : Op := scalar (.andi 6#5 6#5 1#64) 4
def skipProduct : Op := scalar (.branch .eq 6#5 0#5 14#64) 4

theorem exponent_branch_decodes :
    decodeAt 0x62 = some shiftLimb ∧ decodeAt 0x66 = some maskLimb ∧ decodeAt 0x6a = some skipProduct := by
  decide +kernel

private theorem mask_zero (w : BitVec 64) : w &&& 1#64 = 0#64 ↔ w.getLsbD 0 = false := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases w.getLsbD 0 <;> decide +kernel

theorem exponent_branch (s : CPU) (i : Fin 255)
    (counter : s.reg 18#5 = BitVec.ofNat 64 i.val)
    (word : s.reg 6#5 = exponentWord (i.val / 64)) :
    let out := skipProduct.step (maskLimb.step (shiftLimb.step s))
    out.pc = (if exponent.testBit i.val then s.pc + 12#64 else s.pc + 22#64) ∧
      out.reg 18#5 = s.reg 18#5 ∧ out.mem = s.mem := by
  let shifted := shiftLimb.step s
  let masked := maskLimb.step shifted
  have count : ((s.reg 18#5).setWidth 6).toNat = i.val % 64 := by
    rw [counter, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val < 2^64)]
  have result : shifted.reg 6#5 = s.reg 6#5 >>> (i.val % 64) := by
    change ((s.advance 4).put 6#5 (s.reg 6#5 >>> ((s.reg 18#5).setWidth 6).toNat)).reg 6#5 = _
    rw [count]
    simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
  have bit : (shifted.reg 6#5).getLsbD 0 = exponent.testBit i.val := by
    rw [result, word, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    exact exponentBit i.val i.isLt
  have maskedReg : masked.reg 6#5 = shifted.reg 6#5 &&& 1#64 := by
    change ((shifted.advance 4).put 6#5 (shifted.reg 6#5 &&& 1#64)).reg 6#5 = _
    simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
  have maskedPC : masked.pc = s.pc + 8#64 := by
    change s.pc + 4#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have still : masked.reg 18#5 = s.reg 18#5 := by
    change ((shifted.advance 4).put 6#5 (shifted.reg 6#5 &&& 1#64)).reg 18#5 = _
    change (((s.advance 4).put 6#5 (s.reg 6#5 >>> ((s.reg 18#5).setWidth 6).toNat)).advance 4 |>.put
      6#5 (shifted.reg 6#5 &&& 1#64)).reg 18#5 = _
    simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance]
  have untouched : masked.mem = s.mem := rfl
  have zero : masked.reg 6#5 = masked.reg 0#5 ↔ exponent.testBit i.val = false := by
    rw [show masked.reg 0#5 = 0#64 by rfl, maskedReg, mask_zero, bit]
  change (if (masked.reg 6#5 == masked.reg 0#5) = true then {masked with pc := masked.pc + 14#64} else masked.advance 4).pc = _ ∧
    (if (masked.reg 6#5 == masked.reg 0#5) = true then {masked with pc := masked.pc + 14#64} else masked.advance 4).reg 18#5 = _ ∧
    (if (masked.reg 6#5 == masked.reg 0#5) = true then {masked with pc := masked.pc + 14#64} else masked.advance 4).mem = _
  simp only [beq_iff_eq, zero]
  have preserved : masked.regs[18] = s.regs[18] := still
  cases exponent.testBit i.val <;>
    simp [maskedPC, preserved, untouched, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]

end Crypto.X25519.Invert.RISCV64
