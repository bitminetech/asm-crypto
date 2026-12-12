import Proofs.Ed25519PointDecode.RISCV64Code
import Proofs.Ed25519PointDecode.Limbs
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Instruction Branch CPU.reg CPU.advance)
open Crypto.Poly1305.RISCV64 (Op scalar execute decodeChunk)

def rangeWords : List Op :=
  [scalar (.and 5 29 30) 4, scalar (.addi 6 0 (-1#64)) 2, scalar (.branch .ne 5 6 18#64) 4]

def rangeTop : List Op :=
  [scalar (.srli 6 6 1#6) 4, scalar (.branch .ne 31 6 10#64) 4]

def rangeLow : List Op :=
  [scalar (.addi 6 0 (-19#64)) 2, scalar (.branch .geu 28 6 472#64) 4]

theorem range_decodes :
    ((instructions.drop 26).take 7).mapM decodeChunk = some (rangeWords ++ rangeTop ++ rangeLow) := by
  decide +kernel

theorem words_effect (s : CPU) :
    let t := execute rangeWords s
    t.pc = s.pc + (if s.reg 29#5 &&& s.reg 30#5 ≠ 18446744073709551615#64 then 24#64 else 10#64) ∧
    t.reg 31#5 = s.reg 31#5 ∧ t.reg 28#5 = s.reg 28#5 ∧
    t.reg 6#5 = 18446744073709551615#64 ∧ t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem := by
  simp (config := { decide := true }) [execute, rangeWords, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Branch.taken, CPU.advance, BitVec.add_assoc]
  split <;> simp_all (config := { decide := true }) [CPU.reg, Crypto.RISCV64.CPU.put]

theorem top_effect (s : CPU) (allOnes : s.reg 6#5 = 18446744073709551615#64) :
    let t := execute rangeTop s
    t.pc = s.pc + (if s.reg 31#5 ≠ 9223372036854775807#64 then 14#64 else 8#64) ∧
    t.reg 28#5 = s.reg 28#5 ∧ t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem := by
  simp (config := { decide := true }) [execute, rangeTop, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Branch.taken, CPU.advance, BitVec.add_assoc, allOnes]
  split <;> simp_all (config := { decide := true }) [CPU.reg, Crypto.RISCV64.CPU.put]

theorem low_effect (s : CPU) :
    let t := execute rangeLow s
    t.pc = s.pc + (if 18446744073709551597 ≤ (s.reg 28#5).toNat then 474#64 else 6#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem := by
  simp (config := { decide := true }) [execute, rangeLow, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Branch.taken, CPU.advance, BitVec.add_assoc, BitVec.ult]
  split <;> simp_all (config := { decide := true }) [CPU.reg, Crypto.RISCV64.CPU.put]

def runRange (s : CPU) : CPU :=
  let words := execute rangeWords s
  if words.pc = s.pc + 10#64 then
    let top := execute rangeTop words
    if top.pc = s.pc + 18#64 then execute rangeLow top else top
  else words

theorem runRange_effect (s : CPU) (masked : (s.reg 31#5).toNat < 2 ^ 63) :
    let y := assemble (s.reg 28#5).toNat (s.reg 29#5).toNat (s.reg 30#5).toNat (s.reg 31#5).toNat
    let t := runRange s
    t.pc = s.pc + (if PointEncode.prime ≤ y then 492#64 else 24#64) ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 := by
  have check := rejects_range (s.reg 28#5).isLt (s.reg 29#5).isLt (s.reg 30#5).isLt masked
  have words := all_lower_ones (s.reg 29#5) (s.reg 30#5)
  rw [show -1#64 = 18446744073709551615#64 by decide +kernel] at words
  have allOnes (w : BitVec 64) : w = 18446744073709551615#64 ↔ w.toNat = limbBound - 1 := by
    rw [← BitVec.toNat_inj]
    rfl
  have topOnes (w : BitVec 64) : w = 9223372036854775807#64 ↔ w.toNat = topBound - 1 := by
    rw [← BitVec.toNat_inj]
    rfl
  rw [← allOnes, ← allOnes, ← topOnes, ← and_assoc, ← words] at check
  change _ ↔ _ ∧ _ ∧ 18446744073709551597 ≤ (s.reg 28#5).toNat at check
  dsimp only
  simp only [check]
  unfold runRange
  dsimp only
  obtain ⟨pcW, topW, lowW, allW, spW, memW⟩ := words_effect s
  by_cases hw : s.reg 29#5 &&& s.reg 30#5 = 18446744073709551615#64
  · simp only [hw, ne_eq, not_true_eq_false, if_false] at pcW
    rw [if_pos pcW]
    obtain ⟨pcT, lowT, spT, memT⟩ := top_effect (execute rangeWords s) allW
    rw [pcW, topW, BitVec.add_assoc] at pcT
    by_cases ht : s.reg 31#5 = 9223372036854775807#64
    · simp only [ht, ne_eq, not_true_eq_false, if_false, BitVec.reduceAdd] at pcT
      rw [if_pos pcT]
      obtain ⟨pcL, spL, memL⟩ := low_effect (execute rangeTop (execute rangeWords s))
      rw [pcT, lowT, lowW, BitVec.add_assoc] at pcL
      refine ⟨?_, memL.trans (memT.trans memW), spL.trans (spT.trans spW)⟩
      simp only [hw, ht, true_and]
      by_cases hl : 18446744073709551597 ≤ (s.reg 28#5).toNat <;>
        simpa only [hl, if_true, if_false, BitVec.reduceAdd] using pcL
    · simp only [ht, ne_eq, not_false_eq_true, if_true, BitVec.reduceAdd] at pcT
      have skip : (execute rangeTop (execute rangeWords s)).pc ≠ s.pc + 18#64 := by
        rw [pcT]
        bv_kernel
      simp only [if_neg skip, ht, hw, true_and, false_and, if_false]
      exact ⟨pcT, memT.trans memW, spT.trans spW⟩
  · simp only [hw, ne_eq, not_false_eq_true, if_true] at pcW
    have skip : (execute rangeWords s).pc ≠ s.pc + 10#64 := by
      rw [pcW]
      bv_kernel
    simp only [if_neg skip, hw, false_and, if_false]
    exact ⟨pcW, memW, spW⟩

end Crypto.Ed25519.PointDecode.RISCV64
