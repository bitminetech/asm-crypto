import Proofs.Ed25519PointDecode.X86Code
import Proofs.Ed25519PointDecode.Limbs
import Proofs.X86_64.FieldReplay
import X86.Theorems

namespace Crypto.Ed25519.PointDecode.X86_64

open X86
open Crypto.X86_64.FieldReplay (decodeAt)

def rangeWords : List Instr :=
  [⟨.mov .q (.reg .rax) (.reg .r9), 3⟩,
   ⟨.bin .and .q (.reg .rax) (.reg .r10), 3⟩,
   ⟨.un .inc .q (.reg .rax), 3⟩,
   ⟨.jcc .ne 19#64, 2⟩]

def rangeTop : List Instr :=
  [⟨.bin .add .q (.reg .r11) (.reg .r11), 3⟩,
   ⟨.bin .cmp .q (.reg .r11) (.imm (-2#64)), 4⟩,
   ⟨.jcc .ne 10#64, 2⟩]

def rangeLow : List Instr :=
  [⟨.bin .cmp .q (.reg .r8) (.imm (-19#64)), 4⟩,
   ⟨.jcc .ae 935#64, 6⟩]

set_option maxRecDepth 8192 in
theorem range_decodes :
    (instructions.drop 19 |>.take 9).mapM decode = some (rangeWords ++ rangeTop ++ rangeLow) := by
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem rangeWords_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 30#64) = true) :
    let t := run rangeWords s
    t.rip = s.rip + (if s.regs.get .r9 &&& s.regs.get .r10 = 18446744073709551615#64 then 11 else 30) ∧
    t.regs.get .r8 = s.regs.get .r8 ∧ t.regs.get .r11 = s.regs.get .r11 ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp := by
  simp only [rangeWords, run, List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags, Cpu.getReg,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.trunc_q, Value.writeView_q,
    Regs.get_set_same, Regs.get_set_ne, Flags.inc, Flags.fromResult, Flags.addResult,
    Cc.eval, Cpu.undefBit, BitVec.add_assoc, target, wellFormed2, Operand.isMem]
  have flag : Value.isZero .q ((s.regs.get .r9 &&& s.regs.get .r10) + 1#64) =
      decide (s.regs.get .r9 &&& s.regs.get .r10 = 18446744073709551615#64) := by
    simp only [Value.isZero, Value.trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    have zero (x : Val) : x + 1#64 = 0 ↔ x = 18446744073709551615#64 := by bv_kernel
    exact zero _
  rw [flag]
  by_cases h : s.regs.get .r9 &&& s.regs.get .r10 = 18446744073709551615#64 <;>
    simp [h]

set_option maxHeartbeats 1800000 in
theorem rangeTop_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 19#64) = true) :
    let t := run rangeTop s
    t.rip = s.rip + (if s.regs.get .r11 + s.regs.get .r11 = 18446744073709551614#64 then 9 else 19) ∧
    t.regs.get .r8 = s.regs.get .r8 ∧ t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp := by
  simp only [rangeTop, run, List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags, Cpu.getReg,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.trunc_q, Value.writeView_q,
    Regs.get_set_same, Flags.addResult, Flags.sub, Flags.fromResult, Flags.subResult,
    Cc.eval, BitVec.add_assoc, target, wellFormed2, Operand.isMem]
  have flag (x : Val) : Value.isZero .q (x - 18446744073709551614#64) =
      decide (x = 18446744073709551614#64) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Value.isZero, Value.trunc_q, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro hz
      have eq := BitVec.sub_add_cancel x 18446744073709551614#64
      rw [hz] at eq
      exact eq.symm
    · rintro rfl
      exact BitVec.sub_self _
  rw [flag]
  by_cases h : s.regs.get .r11 + s.regs.get .r11 = 18446744073709551614#64 <;> simp [h]

theorem rangeLow_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 945#64) = true) :
    let t := run rangeLow s
    t.rip = s.rip + (if s.regs.get .r8 < 18446744073709551597#64 then 10 else 945) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp := by
  simp only [rangeLow, run, List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags, Cpu.getReg,
    Cpu.readOperand, Value.trunc_q, Flags.sub, Flags.subCF, Value.uval, Cc.eval,
    BitVec.add_assoc, target, wellFormed2, Operand.isMem]
  by_cases h : (s.regs.get .r8).toNat < 18446744073709551597
  · simp [BitVec.lt_def, h, Nat.not_le.mpr h]
  · simp [BitVec.lt_def, h, Nat.le_of_not_gt h]

def runRange (s : Cpu) : Cpu :=
  let words := run rangeWords s
  if words.rip = s.rip + 11#64 then
    let top := run rangeTop words
    if top.rip = s.rip + 20#64 then run rangeLow top else top
  else words

/-- The three linked compare-and-branch groups take the rejection edge exactly
when the masked four-word ordinate is outside the RFC field range. -/
theorem runRange_effect (s : Cpu) (live : s.ms = none)
    (pass : canonical (s.rip + 30#64) = true)
    (fail : canonical (s.rip + 965#64) = true)
    (masked : (s.regs.get .r11).toNat < 2 ^ 63) :
    let y := assemble (s.regs.get .r8).toNat (s.regs.get .r9).toNat
      (s.regs.get .r10).toNat (s.regs.get .r11).toNat
    let t := runRange s
    t.rip = s.rip + (if PointEncode.prime ≤ y then 965 else 30) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp := by
  have r := rejects_range (s.regs.get .r8).isLt (s.regs.get .r9).isLt (s.regs.get .r10).isLt masked
  have midWords := all_lower_ones (s.regs.get .r9) (s.regs.get .r10)
  rw [show (-1#64) = 18446744073709551615#64 by decide +kernel] at midWords
  have topWord := doubled_top_word (s.regs.get .r11) masked
  rw [show (-2#64) = 18446744073709551614#64 by decide +kernel] at topWord
  change (s.regs.get .r11 + s.regs.get .r11 = 18446744073709551614#64 ↔
    (s.regs.get .r11).toNat = topBound - 1) at topWord
  have allOnes (w : Val) : w = 18446744073709551615#64 ↔ w.toNat = limbBound - 1 := by
    rw [← BitVec.toNat_inj]
    rfl
  have check : PointEncode.prime ≤ assemble (s.regs.get .r8).toNat (s.regs.get .r9).toNat
      (s.regs.get .r10).toNat (s.regs.get .r11).toNat ↔
      (s.regs.get .r9 &&& s.regs.get .r10 = 18446744073709551615#64) ∧
      (s.regs.get .r11 + s.regs.get .r11 = 18446744073709551614#64) ∧
      18446744073709551597 ≤ (s.regs.get .r8).toNat := by
    rw [r, midWords, topWord, allOnes, allOnes, and_assoc]
    rfl
  dsimp only
  simp only [check]
  unfold runRange
  dsimp only
  obtain ⟨pcW, lowW, topW, memW, liveW, spW⟩ := rangeWords_effect s live pass
  by_cases hw : s.regs.get .r9 &&& s.regs.get .r10 = 18446744073709551615#64
  · rw [if_pos hw] at pcW
    change (run rangeWords s).rip = s.rip + 11#64 at pcW
    rw [if_pos pcW]
    have passW : canonical ((run rangeWords s).rip + 19#64) = true := by
      simpa only [pcW, BitVec.add_assoc, BitVec.reduceAdd] using pass
    obtain ⟨pcT, lowT, memT, liveT, spT⟩ := rangeTop_effect _ liveW passW
    rw [topW, pcW, BitVec.add_assoc] at pcT
    by_cases ht : s.regs.get .r11 + s.regs.get .r11 = 18446744073709551614#64
    · rw [if_pos ht] at pcT
      change (run rangeTop (run rangeWords s)).rip = s.rip + 20#64 at pcT
      rw [if_pos pcT]
      have failT : canonical ((run rangeTop (run rangeWords s)).rip + 945#64) = true := by
        simpa only [pcT, BitVec.add_assoc, BitVec.reduceAdd] using fail
      obtain ⟨pcL, memL, liveL, spL⟩ := rangeLow_effect _ liveT failT
      rw [pcT, lowT, lowW, BitVec.add_assoc] at pcL
      refine ⟨?_, memL.trans (memT.trans memW), liveL, spL.trans (spT.trans spW)⟩
      by_cases hl : (s.regs.get .r8).toNat < 18446744073709551597
      · simp [hw, ht, BitVec.lt_def, hl, Nat.not_le.mpr hl] at pcL ⊢
        exact pcL
      · simp [hw, ht, BitVec.lt_def, hl, Nat.le_of_not_gt hl] at pcL ⊢
        exact pcL
    · rw [if_neg ht] at pcT
      have skip : (run rangeTop (run rangeWords s)).rip ≠ s.rip + 20#64 := by
        rw [pcT]
        bv_kernel
      rw [if_neg skip]
      simp only [hw, ht, false_and, and_false, if_false]
      exact ⟨pcT, memT.trans memW, liveT, spT.trans spW⟩
  · rw [if_neg hw] at pcW
    have skip : (run rangeWords s).rip ≠ s.rip + 11#64 := by
      rw [pcW]
      bv_kernel
    simp only [if_neg skip, hw, false_and, if_false]
    exact ⟨pcW, memW, liveW, spW⟩

end Crypto.Ed25519.PointDecode.X86_64
