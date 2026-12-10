import Proofs.BlsFpPow.RISCVStandardExponent

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute examine examine_effect exponentAddress)

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)

structure ScanResult {base : Addr} (c : Invocation base) (s out : CPU) (n : Nat) : Prop where
  frame : CallerFrame c out
  pc : out.pc = base + (if rounds c.exponentWords.value n = 0 then 190#64 else 226#64)
  index : rounds c.exponentWords.value n ≠ 0 →
    out.reg 19 = BitVec.ofNat 64 (rounds c.exponentWords.value n - 1)
  digit : rounds c.exponentWords.value n ≠ 0 →
    out.reg 21 = BitVec.ofNat 64 (digit c.exponentWords.value (rounds c.exponentWords.value n - 1))
  memory : out.mem = s.mem

def LatchSite.zeroReturn : LatchSite → Addr
  | .scan => 190#64
  | _ => 396#64

def LatchSite.loopReturn : LatchSite → Addr
  | .scan => 156#64
  | _ => 272#64

theorem scan_latch_pc {base : Addr} {s : CPU} (site : LatchSite) (i : Fin 96)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (counter : s.reg 19 = BitVec.ofNat 64 i.val) :
    (site.out s).pc = base + (if i.val = 0 then site.zeroReturn else site.loopReturn) := by
  unfold LatchSite.out
  rw [(latch_effect s site i counter).pc, pc]
  cases site <;>
    by_cases zero : i.val = 0 <;>
    simp [LatchSite.taken, LatchSite.nonnegative, LatchSite.offset, LatchSite.displacement, zero,
      LatchSite.zeroReturn, LatchSite.loopReturn, Nat.pos_iff_ne_zero, BitVec.add_assoc]

set_option maxRecDepth 17000 in
set_option maxHeartbeats 5500000 in
theorem scan_leading {base : Addr} (c : Invocation base) (s : CPU) (n : Nat) (bound : n < 96)
    (frame : CallerFrame c s) (pc : s.pc = base + 156#64)
    (index : s.reg 19 = BitVec.ofNat 64 n) (code : Code base s)
    (place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) :
    ∃ out events, events.length ≤ 10 * (n + 1) ∧ Serial base s events out ∧ ScanResult c s out (n + 1) := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    let i : Fin 96 := ⟨n, bound⟩
    let e := c.exponentWords.value
    let selected := DigitSite.scan.out s
    obtain ⟨jump, field, keepIdx, keepExp, keepDest, keepStack, sameMem⟩ := DigitSite.scan.effect s e i index
      (exponent_word_at c frame i)
    have inspect := digit_path c .scan frame i index pc code place
    have inspectedFrame := frame.pure keepStack keepDest keepExp sameMem
    by_cases zero : digit e n = 0
    · have atLatch : selected.pc = base + BitVec.ofNat 64 184 := by
        rw [jump, pc]
        change base + 156#64 + 24#64 + (if digit e n != 0 then DigitSite.scan.displacement else 4#64) = _
        simp [zero, BitVec.add_assoc]
      have atIndex : selected.reg 19 = BitVec.ofNat 64 i.val := keepIdx.trans index
      let next := LatchSite.scan.out selected
      have start := LatchSite.scan.path c atLatch (inspect.keeps_own_code code place) (inspect.keeps_placement place)
      have checked := latch_effect selected .scan i atIndex
      have nextFrame := inspectedFrame.pure (checked.regs 2#5 (by decide)) (checked.regs 9#5 (by decide))
        (checked.regs 18#5 (by decide)) checked.memory
      have restPC := scan_latch_pc .scan i atLatch atIndex
      have before := inspect.append start
      have beforeCount : ((observations DigitSite.scan.inspection s) ++ observations LatchSite.scan.code selected).length = 10 := rfl
      have same := checked.memory.trans sameMem
      by_cases last : n = 0
      · subst n
        have finished : rounds e (0 + 1) = 0 := by simp [rounds, zero]
        refine ⟨next, _, ?_, before, ⟨nextFrame, ?_, ?_, ?_, same⟩⟩
        · rw [beforeCount]
        · change next.pc = base + (if rounds e (0 + 1) = 0 then 190#64 else 226#64)
          rw [finished]
          exact restPC
        · exact fun h => (h finished).elim
        · exact fun h => (h finished).elim
      · have positive : 0 < n := Nat.pos_of_ne_zero last
        have nextPC : next.pc = base + 156#64 := by simpa only [i, Fin.val_mk, if_neg last] using restPC
        have lower : n - 1 < n := by omega
        have counts : rounds e (n + 1) = rounds e (n - 1 + 1) := by
          rw [rounds, if_pos zero, Nat.sub_add_cancel positive]
        obtain ⟨out, _, size, finish, result⟩ := ih (n - 1) lower next (lower.trans bound) nextFrame nextPC
          (LatchSite.scan.next_index i atIndex positive) (before.keeps_own_code code place) (before.keeps_placement place)
        refine ⟨out, _, ?_, before.append finish, ⟨result.frame, ?_, ?_, ?_, result.memory.trans same⟩⟩
        · rw [List.length_append, beforeCount]
          omega
        · simpa only [e, counts] using result.pc
        · simpa only [e, ← counts] using result.index
        · simpa only [e, ← counts] using result.digit
    · have done : rounds e (n + 1) = n + 1 := by simp [rounds, zero]
      have ret : selected.pc = base + 226#64 := by
        rw [jump, pc]
        change base + 156#64 + 24#64 + (if digit e n != 0 then 46#64 else 4#64) = _
        simp [zero, BitVec.add_assoc]
      refine ⟨selected, _, ?_, inspect, ⟨inspectedFrame, ?_, ?_, ?_, sameMem⟩⟩
      · change 8 ≤ 10 * (n + 1)
        omega
      · simpa only [e, done, Nat.add_one_ne_zero, if_false] using ret
      · intro _
        change selected.reg 19 = BitVec.ofNat 64 (rounds e (n + 1) - 1)
        rw [done, Nat.add_sub_cancel]
        exact keepIdx.trans index
      · intro _
        change selected.reg 21 = BitVec.ofNat 64 (digit e (rounds e (n + 1) - 1))
        rw [done, Nat.add_sub_cancel]
        exact field

end Crypto.BlsFpPow.RISCV64.Standard
