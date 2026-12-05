import Proofs.BlsFpPow.X86Code
import Proofs.BlsFpPow.DigitWord
import Proofs.KzgFrInverse.X86ExponentTable
import Proofs.X86_64.FieldReplay
import Proofs.Poly1305.X86AeadMacArgs

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.X25519.Invert.X86_64 (shiftByCL shift_data)
open Crypto.X86_64.FieldReplay (decodeAt)
open Crypto.Kzg.FrInverse.X86_64 (tableLoad load_effect)

def selectLimb : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 4#8), 4⟩
def exponentPrefix : List Instr := [move .rcx .r12, selectLimb, tableLoad, move .rcx .r12]

def scaleIndex : Instr := ⟨.shift .shl .q (.reg .rcx) (.imm8 2#8), 4⟩
def sealDigit : Instr := ⟨.bin .and .d (.reg .rax) (.imm 15#64), 3⟩

def examine : List Instr := exponentPrefix ++ [scaleIndex, shiftByCL, sealDigit]

theorem examine_sites :
    ([224, 227, 231, 236, 239, 243, 246].map (decodeAt decodeChunk x86Instructions)) = examine.map some ∧
    ([494, 497, 501, 506, 509, 513, 516].map (decodeAt decodeChunk x86Instructions)) = examine.map some := by
  decide +kernel

def tableAddress (s : Cpu) (i : Nat) : Val :=
  s.regs.get .rbp + BitVec.ofNat 64 (8 * (i / 16))

theorem select_limb_effect (s : Cpu) (live : s.ms = none) :
    let out := step selectLimb s
    out.regs.get .rcx = s.regs.get .rcx >>> 4 ∧ out.rip = s.rip + 4#64 ∧
      out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.get .rbp = s.regs.get .rbp ∧
      out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [selectLimb, step, Cpu.stopped, live, Op.lockIllegal, Flags.shiftCount,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Value.trunc_q, Value.writeView_q, Regs.get_set_same, Regs.get_set_ne]

theorem exponent_prefix (s : Cpu) (i : Fin 96) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    let out := execute exponentPrefix s
    out.rip = s.rip + 15#64 ∧ out.regs.get .rcx = BitVec.ofNat 64 i.val ∧
      out.regs.get .rax = s.mem.readSize .q (tableAddress s i.val) ∧ out.ms = none ∧ out.mem = s.mem ∧
      out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.get .rbp = s.regs.get .rbp := by
  let a := step (move .rcx .r12) s
  let j := step selectLimb a
  let l := step tableLoad j
  have hA := move_effect s .rcx .r12 live
  have liveA : a.ms = none := (congrArg Cpu.ms hA).trans live
  obtain ⟨limb, pcJ, countJ, tableJ, memJ, liveJ⟩ := select_limb_effect a liveA
  have jLimb : j.regs.get .rcx = BitVec.ofNat 64 (i.val / 16) := by
    have aCount : a.regs.get .rcx = BitVec.ofNat 64 i.val := by
      change (step (move .rcx .r12) s).regs.get .rcx = _
      rw [hA, Regs.get_set_same, index]
    rw [limb, aCount]
    apply BitVec.eq_of_toNat_eq
    have fit : i.val < 2 ^ 64 := by have := i.isLt; omega
    have fitLimb : i.val / 16 < 2 ^ 64 := by omega
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt fitLimb]
  have aMem : a.mem = s.mem := by rw [show a = _ from hA]
  have memory : j.mem = s.mem := memJ.trans aMem
  have tableA : a.regs.get .rbp = s.regs.get .rbp := by
    change (step (move .rcx .r12) s).regs.get .rbp = _
    rw [hA, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbp)]
  have address : j.regs.get .rbp + j.regs.get .rcx * 8#64 = tableAddress s i.val := by
    rw [tableJ, jLimb, tableA]
    change s.regs.get .rbp + BitVec.ofNat 64 (i.val / 16) * BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
    rfl
  have fetched := load_effect j liveJ
  have value : l.regs.get .rax = s.mem.readSize .q (tableAddress s i.val) := by
    change (step tableLoad j).regs.get .rax = _
    rw [fetched, Regs.get_set_same, memory, address]
  have count : l.regs.get .r12 = BitVec.ofNat 64 i.val := by
    change (step tableLoad j).regs.get .r12 = _
    rw [fetched, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r12), countJ]
    change (step (move .rcx .r12) s).regs.get .r12 = _
    rw [hA, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .r12), index]
  have lLive : l.ms = none := (congrArg Cpu.ms fetched).trans liveJ
  dsimp only
  change (step (move .rcx .r12) l).rip = _ ∧ (step (move .rcx .r12) l).regs.get .rcx = _ ∧
    (step (move .rcx .r12) l).regs.get .rax = _ ∧ (step (move .rcx .r12) l).ms = _ ∧
    (step (move .rcx .r12) l).mem = _ ∧ (step (move .rcx .r12) l).regs.get .r12 = _ ∧
    (step (move .rcx .r12) l).regs.get .rbp = _
  rw [move_effect _ _ _ lLive, Regs.get_set_same,
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rax),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .r12),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbp), count]
  have tableL : l.regs.get .rbp = s.regs.get .rbp := by
    change (step tableLoad j).regs.get .rbp = _
    rw [fetched, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbp), tableJ, tableA]
  refine ⟨?_, rfl, value, lLive, (congrArg Cpu.mem fetched).trans memory, index.symm, tableL⟩
  change (step tableLoad j).rip + 3#64 = _
  rw [fetched]
  change j.rip + 5#64 + 3#64 = _
  rw [pcJ, show a.rip = s.rip + 3#64 from congrArg Cpu.rip hA]
  simp only [BitVec.add_assoc]
  rfl

theorem scale_effect (s : Cpu) (live : s.ms = none) :
    let out := step scaleIndex s
    out.regs.get .rcx = s.regs.get .rcx <<< 2 ∧ out.rip = s.rip + 4#64 ∧
      out.regs.get .rax = s.regs.get .rax ∧ out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [scaleIndex, step, Cpu.stopped, live, Op.lockIllegal, Flags.shiftCount,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Value.trunc_q, Value.writeView_q, Regs.get_set_same, Regs.get_set_ne]

theorem mask_effect (s : Cpu) (live : s.ms = none) :
    let out := step sealDigit s
    out.regs.get .rax = s.regs.get .rax &&& 15#64 ∧
      Cc.e.eval out.flags = ((s.regs.get .rax &&& 15#64) == 0#64) ∧
      out.rip = s.rip + 3#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  simp [sealDigit, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Value.writeView, Size.mask,
    Regs.get_set_same, BitVec.and_assoc]

set_option maxRecDepth 12000 in
theorem examine_effect (s : Cpu) (e : Nat) (i : Fin 96) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (literal : s.mem.readSize .q (tableAddress s i.val) = exponentWord e (i.val / 16)) :
    let out := execute examine s
    out.regs.get .rax = BitVec.ofNat 64 (digit e i.val) ∧
      Cc.e.eval out.flags = (BitVec.ofNat 64 (digit e i.val) == 0#64) ∧
      out.rip = s.rip + 25#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  let start := execute exponentPrefix s
  let scaled := step scaleIndex start
  let shifted := step shiftByCL scaled
  obtain ⟨pc, rcx, base, initialLive, initialMem, _, _⟩ := exponent_prefix s i live counter
  obtain ⟨scale, scalePC, scaleA, scaleMem, scaleLive⟩ := scale_effect start initialLive
  obtain ⟨shift, shiftPC, shiftLive, shiftMem⟩ := shift_data scaled scaleLive
  obtain ⟨low, zero, maskPC, maskMem, maskLive⟩ := mask_effect shifted shiftLive
  have countChecks : ∀ digitIndex : Fin 96,
      ((BitVec.ofNat 64 digitIndex.val <<< 2).toNat % 64) = 4 * digitIndex.val % 64 := by
    decide +kernel
  have count := countChecks i
  have word : shifted.regs.get .rax &&& 15#64 = BitVec.ofNat 64 (digit e i.val) := by
    rw [shift, scale, rcx, scaleA, base, literal, count]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((digit_bound e i.val).trans (by decide))]
    exact digit_from_word e i.val
  change (step sealDigit shifted).regs.get .rax = _ ∧ Cc.e.eval (step sealDigit shifted).flags = _ ∧
    (step sealDigit shifted).rip = _ ∧ (step sealDigit shifted).mem = _ ∧ (step sealDigit shifted).ms = _
  refine ⟨low.trans word, zero.trans (congrArg (fun w => w == 0#64) word), ?_,
    maskMem.trans (shiftMem.trans (scaleMem.trans initialMem)), maskLive⟩
  rw [maskPC, shiftPC, scalePC, pc]
  simp only [BitVec.add_assoc]
  rfl

end Crypto.BlsFpPow.X86_64
