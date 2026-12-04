import Proofs.X25519Invert.X86Latch
import Reference.X25519Invert

namespace Crypto.X25519.Invert.X86_64

open X86

def shiftByCL : Instr := ⟨.shift .shr .q (.reg .rax) .cl, 3⟩
def testLowBit : Instr := ⟨.bin .test .b (.reg .rax) (.imm 1), 2⟩
def skipZero : Instr := ⟨.jcc .e 18#64, 2⟩

theorem exponent_branch_decodes :
    decodeAt 0x86 = some shiftByCL ∧ decodeAt 0x89 = some testLowBit ∧ decodeAt 0x8b = some skipZero := by
  decide +kernel

private theorem count_eq (s : Cpu) : Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8) =
    (s.regs.get .rcx).toNat % 64 := by
  rw [show s.getReg .b .rcx = s.regs.get .rcx &&& 255#64 by rfl]
  simp only [Flags.shiftCount, BitVec.toNat_setWidth, BitVec.toNat_and]
  change (((s.regs.get .rcx).toNat &&& 255) % 256) % 64 = _
  rw [show (s.regs.get .rcx).toNat &&& 255 = (s.regs.get .rcx).toNat % 256 from
    Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 256)]

set_option maxHeartbeats 1000000 in
theorem shift_data (s : Cpu) (live : s.ms = none) :
    let out := step shiftByCL s
    out.regs.get .rax = s.regs.get .rax >>> ((s.regs.get .rcx).toNat % 64) ∧
      out.rip = s.rip + 3#64 ∧ out.ms = none ∧ out.mem = s.mem := by
  simp only [shiftByCL, step, Cpu.stopped, live, Op.lockIllegal, Bool.false_eq_true, if_false,
    Option.isSome_none, count_eq]
  have full (w : BitVec 64) : w &&& 18446744073709551615#64 = w := BitVec.and_allOnes
  by_cases zero : (s.regs.get .rcx).toNat % 64 = 0 <;>
    simp_all [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Cpu.undefBit, Cpu.setFlags, Value.trunc, Value.writeView, Size.mask, Regs.get_set_same, full]

private theorem testedBit (w : BitVec 64) : (w &&& 1#64 == 0#64) = !w.getLsbD 0 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases w.getLsbD 0 <;> decide +kernel

set_option maxHeartbeats 1000000 in
theorem test_data (s : Cpu) (live : s.ms = none) :
    let out := step testLowBit s
    Cc.e.eval out.flags = !(s.regs.get .rax).getLsbD 0 ∧
      out.rip = s.rip + 2#64 ∧ out.ms = none ∧ out.mem = s.mem := by
  have mask : 1#64 &&& Size.b.mask = 1#64 := rfl
  have low : Size.b.mask &&& 1#64 = 1#64 := rfl
  simp [testLowBit, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cc.eval, Flags.logic, Flags.fromResult,
    Value.isZero, Value.trunc, BitVec.and_assoc, mask, low, testedBit]

theorem exponent_branch (s : Cpu) (i : Fin 255) (live : s.ms = none)
    (counter : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (limb : s.regs.get .rax = exponentWord (i.val / 64))
    (canonicalTarget : canonical (s.rip + 25#64) = true) :
    let out := step skipZero (step testLowBit (step shiftByCL s))
    out.rip = (if exponent.testBit i.val then s.rip + 7#64 else s.rip + 25#64) ∧
      out.ms = none ∧ out.mem = s.mem := by
  let shifted := step shiftByCL s
  let tested := step testLowBit shifted
  obtain ⟨word, shiftPC, shiftLive, shiftMemory⟩ := shift_data s live
  obtain ⟨flag, testPC, testLive, testMemory⟩ := test_data shifted shiftLive
  have bit : (shifted.regs.get .rax).getLsbD 0 = exponent.testBit i.val := by
    change ((step shiftByCL s).regs.get .rax).getLsbD 0 = _
    have count : (BitVec.ofNat 64 i.val).toNat = i.val := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    rw [word, counter, limb, count, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    exact exponentBit i.val i.isLt
  have jump : tested.rip + 2#64 + 18#64 = s.rip + 25#64 := by
    change (step testLowBit shifted).rip + 2#64 + 18#64 = _
    rw [testPC, show shifted.rip = _ from shiftPC]
    simp only [BitVec.add_assoc]
    rfl
  change (step ⟨.jcc .e 18#64, 2⟩ tested).rip = _ ∧
    (step ⟨.jcc .e 18#64, 2⟩ tested).ms = _ ∧ (step ⟨.jcc .e 18#64, 2⟩ tested).mem = _
  rw [step_jcc _ _ testLive (by intro _; rwa [jump])]
  refine ⟨?_, testLive, testMemory.trans shiftMemory⟩
  change (if Cc.e.eval (step testLowBit shifted).flags then tested.rip + 2#64 + 18#64 else tested.rip + 2#64) = _
  rw [flag, bit, jump, show tested.rip = _ from testPC, show shifted.rip = _ from shiftPC]
  cases exponent.testBit i.val <;> simp [BitVec.add_assoc]

end Crypto.X25519.Invert.X86_64
