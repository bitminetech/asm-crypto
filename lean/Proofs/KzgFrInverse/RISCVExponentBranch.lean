import Proofs.KzgFrInverse.RISCVCode
import Proofs.KzgFrPow.ExponentWords

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.Kzg.FrPow (ExponentWords inverseWords)

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

def shiftLimb : Op := .shiftRight 5#5 5#5 19#5
def maskLimb : Op := scalar (.andi 5#5 5#5 1#64) 4
inductive TestSite where
  | scan | round

def TestSite.branch (site : TestSite) : Op :=
  match site with
  | .scan => scalar (.branch .ne 5#5 0#5 12#64) 4
  | .round => scalar (.branch .eq 5#5 0#5 14#64) 4

def TestSite.next (site : TestSite) (pc : Addr) (bit : Bool) : Addr :=
  match site with
  | .scan => if bit then pc + 20#64 else pc + 12#64
  | .round => if bit then pc + 12#64 else pc + 22#64

abbrev skipProduct := TestSite.round.branch

set_option maxRecDepth 8192 in
theorem exponent_branch_decodes :
    powerAt 0x6c = some shiftLimb ∧ powerAt 0x70 = some maskLimb ∧ powerAt 0x74 = some TestSite.scan.branch ∧
    powerAt 0x96 = some shiftLimb ∧ powerAt 0x9a = some maskLimb ∧ powerAt 0x9e = some skipProduct := by
  decide +kernel

private theorem mask_zero (w : BitVec 64) : w &&& 1#64 = 0#64 ↔ w.getLsbD 0 = false := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases w.getLsbD 0 <;> decide +kernel

theorem exponent_branch_at {e : ExponentWords} (site : TestSite) (s : CPU) (i : Fin 256)
    (counter : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (word : s.reg 5#5 = e.word (i.val / 64)) :
    let out := site.branch.step (maskLimb.step (shiftLimb.step s))
    out.pc = site.next s.pc (e.value.testBit i.val) ∧
      out.reg 19#5 = s.reg 19#5 ∧ out.mem = s.mem := by
  let shifted := shiftLimb.step s
  let masked := maskLimb.step shifted
  have count : ((s.reg 19#5).setWidth 6).toNat = i.val % 64 := by
    rw [counter, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val < 2^64)]
  have result : shifted.reg 5#5 = s.reg 5#5 >>> (i.val % 64) := by
    change ((s.advance 4).put 5#5 (s.reg 5#5 >>> ((s.reg 19#5).setWidth 6).toNat)).reg 5#5 = _
    rw [count]
    simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
  have bit : (shifted.reg 5#5).getLsbD 0 = e.value.testBit i.val := by
    rw [result, word, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    exact e.bit_correct i.val i.isLt
  have maskedReg : masked.reg 5#5 = shifted.reg 5#5 &&& 1#64 := by
    change ((shifted.advance 4).put 5#5 (shifted.reg 5#5 &&& 1#64)).reg 5#5 = _
    simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
  have maskedPC : masked.pc = s.pc + 8#64 := by
    change s.pc + 4#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have still : masked.reg 19#5 = s.reg 19#5 := by
    change ((shifted.advance 4).put 5#5 (shifted.reg 5#5 &&& 1#64)).reg 19#5 = _
    change (((s.advance 4).put 5#5 (s.reg 5#5 >>> ((s.reg 19#5).setWidth 6).toNat)).advance 4 |>.put
      5#5 (shifted.reg 5#5 &&& 1#64)).reg 19#5 = _
    simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance]
  have untouched : masked.mem = s.mem := rfl
  have zero : masked.reg 5#5 = masked.reg 0#5 ↔ e.value.testBit i.val = false := by
    rw [show masked.reg 0#5 = 0#64 by rfl, maskedReg, mask_zero, bit]
  have preserved : masked.regs[19] = s.regs[19] := still
  have equalFlag : (masked.reg 5#5 == masked.reg 0#5) = !e.value.testBit i.val := by
    cases bitValue : e.value.testBit i.val with
    | false => exact beq_iff_eq.mpr (zero.mpr bitValue)
    | true =>
      apply Bool.eq_false_iff.mpr
      intro flag
      have bad := zero.mp (beq_iff_eq.mp flag)
      simp [bitValue] at bad
  have unequalFlag : (masked.reg 5#5 != masked.reg 0#5) = e.value.testBit i.val := by
    change (!(masked.reg 5#5 == masked.reg 0#5)) = e.value.testBit i.val
    simp [equalFlag]
  cases site with
  | scan =>
    change (let out := if (masked.reg 5#5 != masked.reg 0#5) = true then {masked with pc := masked.pc + 12#64}
      else masked.advance 4; out.pc = _ ∧ out.reg 19#5 = s.reg 19#5 ∧ out.mem = s.mem)
    simp only [unequalFlag]
    cases e.value.testBit i.val <;>
      simp [TestSite.next, maskedPC, preserved, untouched, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]
  | round =>
    change (let out := if (masked.reg 5#5 == masked.reg 0#5) = true then {masked with pc := masked.pc + 14#64}
      else masked.advance 4; out.pc = _ ∧ out.reg 19#5 = s.reg 19#5 ∧ out.mem = s.mem)
    simp only [equalFlag]
    cases e.value.testBit i.val <;>
      simp [TestSite.next, maskedPC, preserved, untouched, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]

theorem exponent_branch (s : CPU) (i : Fin 256)
    (counter : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (word : s.reg 5#5 = exponentWord (i.val / 64)) :
    let out := skipProduct.step (maskLimb.step (shiftLimb.step s))
    out.pc = (if inverseExponent.testBit i.val then s.pc + 12#64 else s.pc + 22#64) ∧
      out.reg 19#5 = s.reg 19#5 ∧ out.mem = s.mem :=
  exponent_branch_at (e := inverseWords) .round s i counter word

end Crypto.Kzg.FrInverse.RISCV64
