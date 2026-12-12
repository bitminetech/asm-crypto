import Proofs.Ed25519PointDecode.ARM64Code
import Proofs.Ed25519PointDecode.Limbs

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (runDecoded)

def rangeWords : List Instr :=
  [.logicalShift .W64 .AND (.gpr 13#5) (.gpr 10#5) (.gpr 11#5) .LSL 0,
   .addSubImm .W64 .ADDS .xzr (.gpr 13#5) 1#12 false,
   .bCond .NE 24#64]

def rangeTop : List Instr :=
  [.moveWide .W64 .MOVN (.gpr 13#5) 32768#16 48,
   .addSubShift .W64 .SUBS .xzr (.gpr 12#5) (.gpr 13#5) .LSL 0,
   .bCond .NE 12#64]

def rangeLow : List Instr :=
  [.addSubImm .W64 .ADDS .xzr (.gpr 9#5) 19#12 false,
   .bCond .CS 624#64]

theorem range_decodes :
    ((List.range 8).mapM fun i => decodeAt program (60 + 4 * i)) =
      some (rangeWords ++ rangeTop ++ rangeLow) := by
  decide +kernel

private theorem branch_effect (s : State) (cond : CondCode) (offset : BitVec 64) :
    let t := execInstWithSvc noSyscalls (.bCond cond offset) s
    t.pc = s.pc + (if ConditionHolds cond s.pstate then offset else 4#64) ∧
    t.mem = s.mem ∧ t.regs = s.regs ∧ t.sp = s.sp ∧ t.status = s.status := by
  simp only [execInstWithSvc]
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem wordFlag (w : BitVec 64) : ConditionHolds .NE (AddWithCarry64 w 1#64 false).2 =
    decide (w ≠ 18446744073709551615#64) := by
  simp only [ConditionHolds, AddWithCarry64]
  bv_kernel

private theorem topFlag (w : BitVec 64) : ConditionHolds .NE
    (AddWithCarry64 w (~~~9223372036854775807#64) true).2 =
      decide (w ≠ 9223372036854775807#64) := by
  simp only [ConditionHolds, AddWithCarry64]
  bv_kernel

private theorem lowFlag (w : BitVec 64) : ConditionHolds .CS (AddWithCarry64 w 19#64 false).2 =
    decide (18446744073709551597#64 ≤ w) := by
  simp only [ConditionHolds, AddWithCarry64, Bool.false_eq_true, if_false, BitVec.zero_add, BitVec.zeroExtend]
  change (19#65 + w.setWidth 65).msb = decide (18446744073709551597 ≤ w.toNat)
  rw [BitVec.msb_eq_decide, BitVec.toNat_add]
  simp only [BitVec.reduceToNat, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65)]
  have sumFits : 19 + w.toNat < 2 ^ 65 := by have := w.isLt; omega
  rw [Nat.mod_eq_of_lt sumFits]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem words_effect (s : State) :
    let t := runDecoded rangeWords s
    t.pc = s.pc + (if s.readReg64 (.gpr 10#5) &&& s.readReg64 (.gpr 11#5) ≠
      18446744073709551615#64 then 32#64 else 12#64) ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 (.gpr 9#5) = s.readReg64 (.gpr 9#5) ∧
    t.readReg64 (.gpr 12#5) = s.readReg64 (.gpr 12#5) := by
  let ready := runDecoded (rangeWords.take 2) s
  have event := branch_effect ready .NE 24#64
  have pc : ready.pc = s.pc + 8#64 := by
    change s.pc + 4#64 + 4#64 = s.pc + 8#64
    bv_omega
  have flag : ConditionHolds .NE ready.pstate = decide
      (s.readReg64 (.gpr 10#5) &&& s.readReg64 (.gpr 11#5) ≠ 18446744073709551615#64) := by
    change ConditionHolds .NE
      (AddWithCarry64 (s.readReg64 (.gpr 10#5) &&& (s.readReg64 (.gpr 11#5) <<< 0)) 1#64 false).2 = _
    rw [BitVec.shiftLeft_zero]
    exact wordFlag _
  obtain ⟨branch, mem, regs, sp, status⟩ := event
  change (runDecoded rangeWords s).pc = _ at branch
  rw [flag, pc] at branch
  simp only [decide_eq_true_eq] at branch
  refine ⟨?_, mem, sp, status, ?_, ?_⟩
  · rw [branch]
    split <;> simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · change (execInstWithSvc noSyscalls (.bCond .NE 24#64) ready).readReg64 (.gpr 9#5) = _
    simp only [State.readReg64, regs]
    rfl
  · change (execInstWithSvc noSyscalls (.bCond .NE 24#64) ready).readReg64 (.gpr 12#5) = _
    simp only [State.readReg64, regs]
    rfl

theorem top_effect (s : State) :
    let t := runDecoded rangeTop s
    t.pc = s.pc + (if s.readReg64 (.gpr 12#5) ≠ 9223372036854775807#64 then 20#64 else 12#64) ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 (.gpr 9#5) = s.readReg64 (.gpr 9#5) := by
  let ready := runDecoded (rangeTop.take 2) s
  have pc : ready.pc = s.pc + 8#64 := by
    change s.pc + 4#64 + 4#64 = s.pc + 8#64
    bv_omega
  have flag : ConditionHolds .NE ready.pstate = decide
      (s.readReg64 (.gpr 12#5) ≠ 9223372036854775807#64) := by
    change ConditionHolds .NE (AddWithCarry64
      (s.readReg64 (.gpr 12#5)) (~~~9223372036854775807#64) true).2 = _
    exact topFlag _
  obtain ⟨branch, mem, regs, sp, status⟩ := branch_effect ready .NE 12#64
  change (runDecoded rangeTop s).pc = _ at branch
  rw [flag, pc] at branch
  simp only [decide_eq_true_eq] at branch
  refine ⟨?_, mem, sp, status, ?_⟩
  · rw [branch]
    split <;> simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · change (execInstWithSvc noSyscalls (.bCond .NE 12#64) ready).readReg64 (.gpr 9#5) = _
    simp only [State.readReg64, regs]
    rfl

theorem low_effect (s : State) :
    let t := runDecoded rangeLow s
    t.pc = s.pc + (if 18446744073709551597#64 ≤ s.readReg64 (.gpr 9#5) then 628#64 else 8#64) ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status := by
  let ready := runDecoded (rangeLow.take 1) s
  have pc : ready.pc = s.pc + 4#64 := rfl
  have flag : ConditionHolds .CS ready.pstate = decide
      (18446744073709551597#64 ≤ s.readReg64 (.gpr 9#5)) := lowFlag _
  obtain ⟨branch, mem, _, sp, status⟩ := branch_effect ready .CS 624#64
  change (runDecoded rangeLow s).pc = _ at branch
  rw [flag, pc] at branch
  simp only [decide_eq_true_eq] at branch
  refine ⟨?_, mem, sp, status⟩
  rw [branch]
  split <;> simp only [BitVec.add_assoc, BitVec.reduceAdd]

def runRange (s : State) : State :=
  let words := runDecoded rangeWords s
  if words.pc = s.pc + 12#64 then
    let top := runDecoded rangeTop words
    if top.pc = s.pc + 24#64 then runDecoded rangeLow top else top
  else words

theorem runRange_effect (s : State) (masked : (s.readReg64 (.gpr 12#5)).toNat < 2 ^ 63) :
    let y := assemble (s.readReg64 (.gpr 9#5)).toNat (s.readReg64 (.gpr 10#5)).toNat
      (s.readReg64 (.gpr 11#5)).toNat (s.readReg64 (.gpr 12#5)).toNat
    let t := runRange s
    t.pc = s.pc + (if PointEncode.prime ≤ y then 652#64 else 32#64) ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status := by
  have check := rejects_range (s.readReg64 (.gpr 9#5)).isLt
    (s.readReg64 (.gpr 10#5)).isLt (s.readReg64 (.gpr 11#5)).isLt masked
  have words := all_lower_ones (s.readReg64 (.gpr 10#5)) (s.readReg64 (.gpr 11#5))
  rw [show -1#64 = 18446744073709551615#64 by decide +kernel] at words
  have allOnes (w : BitVec 64) : w = 18446744073709551615#64 ↔ w.toNat = limbBound - 1 := by
    rw [← BitVec.toNat_inj]
    rfl
  have topOnes (w : BitVec 64) : w = 9223372036854775807#64 ↔ w.toNat = topBound - 1 := by
    rw [← BitVec.toNat_inj]
    rfl
  rw [← allOnes, ← allOnes, ← topOnes, ← and_assoc, ← words] at check
  change _ ↔ _ ∧ _ ∧ 18446744073709551597 ≤ (s.readReg64 (.gpr 9#5)).toNat at check
  dsimp only
  simp only [check]
  unfold runRange
  dsimp only
  obtain ⟨pcW, memW, spW, statusW, lowW, topW⟩ := words_effect s
  by_cases hw : s.readReg64 (.gpr 10#5) &&& s.readReg64 (.gpr 11#5) = 18446744073709551615#64
  · simp only [hw, ne_eq, not_true_eq_false, if_false] at pcW
    rw [if_pos pcW]
    obtain ⟨pcT, memT, spT, statusT, lowT⟩ := top_effect (runDecoded rangeWords s)
    rw [pcW, topW, BitVec.add_assoc] at pcT
    by_cases ht : s.readReg64 (.gpr 12#5) = 9223372036854775807#64
    · simp only [ht, ne_eq, not_true_eq_false, if_false, BitVec.reduceAdd] at pcT
      rw [if_pos pcT]
      obtain ⟨pcL, memL, spL, statusL⟩ := low_effect (runDecoded rangeTop (runDecoded rangeWords s))
      rw [pcT, lowT, lowW, BitVec.add_assoc] at pcL
      refine ⟨?_, memL.trans (memT.trans memW), spL.trans (spT.trans spW),
        statusL.trans (statusT.trans statusW)⟩
      simp only [hw, ht, true_and]
      by_cases hl : 18446744073709551597 ≤ (s.readReg64 (.gpr 9#5)).toNat <;>
        simpa only [BitVec.le_def, BitVec.reduceToNat, hl, if_true, if_false, BitVec.reduceAdd] using pcL
    · simp only [ht, ne_eq, not_false_eq_true, if_true, BitVec.reduceAdd] at pcT
      have skip : (runDecoded rangeTop (runDecoded rangeWords s)).pc ≠ s.pc + 24#64 := by
        rw [pcT]
        bv_kernel
      simp only [if_neg skip, ht, hw, true_and, false_and, if_false]
      exact ⟨pcT, memT.trans memW, spT.trans spW, statusT.trans statusW⟩
  · simp only [hw, ne_eq, not_false_eq_true, if_true] at pcW
    have skip : (runDecoded rangeWords s).pc ≠ s.pc + 12#64 := by
      rw [pcW]
      bv_kernel
    simp only [if_neg skip, hw, false_and, if_false]
    exact ⟨pcW, memW, spW, statusW⟩

end Crypto.Ed25519.PointDecode.ARM64
