import Proofs.BlsFpPow.ARMFourSquares
import Proofs.BlsFpPow.ARMDigitProduct
import Proofs.BlsFpPow.ARMRoundEntry

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem compute_digit {base : Word} (c : Invocation base) {s : State} {n : Nat} (a : Accumulator c s n)
    (i : Fin 96) (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (pc : s.pc = base + 344#64)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem) (multiply : (imageAt base .product).CodeLoaded s.mem) :
    let d := digit c.exponentWords.value i.val
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ Accumulator c out (n + d) ∧
      out.pc = base + 396#64 ∧ out.readReg64 .x21 = s.readReg64 .x21 := by
  let e := c.exponentWords.value
  let d := digit e i.val
  let inspected := runDecoded inspect s
  let branch := execute DigitSite.round.test inspected
  have input := (exponent_available c a.frame).atDigit i
  obtain ⟨early, checked, effect, jump, memory, stack, live⟩ :=
    DigitSite.round.path e i pc wrapper a.frame.active index input.1 input.2
  change LinkedExecution (imageAt base) s early branch at checked
  change Inspected s inspected d at effect
  change branch.pc = base + BitVec.ofNat 64 (DigitSite.round.next d) at jump
  have result := (DigitSite.round.registers inspected .x19).trans effect.result
  have exp := (DigitSite.round.registers inspected .x20).trans effect.address
  have cursor := (DigitSite.round.registers inspected .x21).trans effect.index
  have next := a.move memory stack (live.trans a.frame.active) result exp
  by_cases zero : d = 0
  · have value : Accumulator c branch (n + d) := by
      rw [zero, Nat.add_zero]
      exact next
    have donePC : branch.pc = base + 396#64 := by simpa only [DigitSite.next, zero, if_true] using jump
    exact ⟨branch, early, checked, value, donePC, cursor⟩
  · let chosen : Fin 16 := ⟨d, digit_bound _ _⟩
    have more : branch.pc = base + 368#64 := by simpa only [DigitSite.next, zero, if_false] using jump
    have observed : branch.readReg64 .x22 = BitVec.ofNat 64 chosen.val :=
      (DigitSite.round.registers inspected .x22).trans effect.value
    obtain ⟨out, later, executed, value, donePC, sameIndex⟩ := multiply_digit c next chosen observed more
      (checked.keeps_code wrapper) (checked.keeps_code multiply)
    exact ⟨out, early ++ later, checked.append executed, value, donePC, sameIndex.trans cursor⟩

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem execute_round {base : Word} (c : Invocation base) {s : State} {n left : Nat}
    (a : RoundEntry c s left n) (positive : 0 < left) (fits : left ≤ 96)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem) (multiply : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧
      RoundEntry c out (left - 1) (appendDigit n (digit c.exponentWords.value (left - 1))) := by
  let i : Fin 96 := ⟨left - 1, by omega⟩
  have pc : s.pc = base + 280#64 := by
    simpa only [Nat.ne_of_gt positive, if_false] using a.pc
  obtain ⟨squares, _, prefixPath, squared, testPC, squareIndex⟩ := four_squares c a.accum pc wrapper multiply
  have index : squares.readReg64 .x21 = BitVec.ofNat 64 i.val := squareIndex.trans (a.cursor (Nat.ne_of_gt positive))
  obtain ⟨before, _, digits, afterDigit, latchPC, lastIndex⟩ := compute_digit c squared i index testPC
    (prefixPath.keeps_code wrapper) (prefixPath.keeps_code multiply)
  have advanced := round_progress before i (lastIndex.trans index)
  let out := runDecoded roundLatch before
  have live : out.status = .Running := advanced.2.2.2.trans afterDigit.frame.active
  have head := prefixPath.append digits
  have latchBytes : Checked 396 roundLatch := by decide +kernel
  obtain ⟨_, _, latch⟩ := wrapper_fragment latchBytes latchPC (head.keeps_code wrapper) live
  have stack : out.sp = before.sp := latch_registers before .GE (-120#64) .sp (by decide)
  have dst : out.readReg64 .x19 = before.readReg64 .x19 := latch_registers before .GE (-120#64) .x19 (by decide)
  have exp : out.readReg64 .x20 = before.readReg64 .x20 := latch_registers before .GE (-120#64) .x20 (by decide)
  have accum := afterDigit.move advanced.2.2.1 stack live dst exp
  refine ⟨out, _, head.append latch, ⟨accum, ?_, ?_⟩⟩
  · have step := advanced.1
    change out.pc = (if 0 < left - 1 then before.pc + 4 - 120#64 else before.pc + 8#64) at step
    change out.pc = base + _
    rw [step, latchPC]
    by_cases done : left - 1 = 0
    · simp [done, BitVec.add_assoc]
    · have progress : 0 < left - 1 := Nat.pos_of_ne_zero done
      simp only [done, progress, if_true, if_false]
      bv_omega
  · intro more
    change out.readReg64 .x21 = _
    rw [advanced.2.1, lastIndex, index]
    exact index_decreases _ (Nat.pos_of_ne_zero more)

end Crypto.BlsFpPow.ARM64
