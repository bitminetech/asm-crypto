import Proofs.BlsFpPow.ARMDigitPublic
import Proofs.BlsFpPow.ARMDigitProductPublic

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)

structure RoundDigit {base : Word} (c : Invocation base) (s : State) (n e : Nat) (i : Fin 96) : Prop where
  value : Accumulator c s n
  exponent : c.exponentWords.value = e
  index : s.readReg64 .x21 = BitVec.ofNat 64 i.val
  pc : s.pc = base + 344#64
  wrapper : (imageAt base .wrapper).CodeLoaded s.mem
  multiply : (imageAt base .product).CodeLoaded s.mem

private def digitBranch (s : State) := execute DigitSite.round.test (runDecoded inspect s)

private structure AfterDigit {base : Word} (c : Invocation base) (s : State) (n e : Nat) (i : Fin 96) : Prop where
  value : Accumulator c (digitBranch s) n
  index : (digitBranch s).readReg64 .x21 = s.readReg64 .x21
  selected : (digitBranch s).readReg64 .x22 = BitVec.ofNat 64 (digit e i.val)
  pc : (digitBranch s).pc = base + BitVec.ofNat 64 (DigitSite.round.next (digit e i.val))

private theorem RoundDigit.readable {base : Word} {c : Invocation base} {s : State} {n e : Nat} {i : Fin 96}
    (start : RoundDigit c s n e i) : EncodedExponent s e :=
  start.exponent ▸ exponent_available c start.value.frame

set_option maxRecDepth 17000 in
private theorem RoundDigit.after {base : Word} {c : Invocation base} {s : State} {n e : Nat} {i : Fin 96}
    (start : RoundDigit c s n e i) : AfterDigit c s n e i := by
  have input := start.readable.atDigit i
  obtain ⟨_, details, pc, memory, sp, live⟩ := DigitSite.round.path_observed e i start.pc start.wrapper
    start.value.frame.active start.index input.1 input.2
  refine ⟨?_, (DigitSite.round.registers _ .x21).trans details.index,
    (DigitSite.round.registers _ .x22).trans details.value, pc⟩
  exact start.value.move memory sp (live.trans start.value.frame.active)
    ((DigitSite.round.registers _ .x19).trans details.result) ((DigitSite.round.registers _ .x20).trans details.address)

structure ComputedDigit {base : Word} (c : Invocation base) (s out : State) (n : Nat) : Prop where
  value : Accumulator c out n
  pc : out.pc = base + 396#64
  index : out.readReg64 .x21 = s.readReg64 .x21

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem compute_digit_paired {base : Word} {c d : Invocation base} {s t : State} {n e : Nat} {i : Fin 96}
    (left : RoundDigit c s n e i) (right : RoundDigit d t n e i) (sp : c.cpu.sp = d.cpu.sp)
    (exp : (exponentArea c.cpu).base = (exponentArea d.cpu).base) :
    ∃ outS outT events, events.length ≤ 464 ∧
      LinkedExecution (imageAt base) s events outS ∧ LinkedExecution (imageAt base) t events outT ∧
      ComputedDigit c s outS (n + digit e i.val) ∧ ComputedDigit d t outT (n + digit e i.val) := by
  have readS := left.readable.atDigit i
  have readT := right.readable.atDigit i
  have stack := left.value.frame.working.stack.trans
    ((congrArg (· - 912#64) sp).trans right.value.frame.working.stack.symm)
  have address := left.value.frame.exponent.trans (exp.trans right.value.frame.exponent.symm)
  have known : DigitPublic s t i := ⟨stack, address, left.index, right.index⟩
  obtain ⟨head, headCount, headS, headT⟩ := DigitSite.round.paired e i left.pc right.pc left.wrapper right.wrapper known
    left.value.frame.active right.value.frame.active readS.1 readT.1 readS.2 readT.2
  have stateS := left.after
  have stateT := right.after
  by_cases isZero : digit e i.val = 0
  · have valueS : Accumulator c (digitBranch s) (n + digit e i.val) := by simpa only [isZero, Nat.add_zero] using stateS.value
    have valueT : Accumulator d (digitBranch t) (n + digit e i.val) := by simpa only [isZero, Nat.add_zero] using stateT.value
    exact ⟨digitBranch s, digitBranch t, head, by omega, headS, headT,
      ⟨valueS, by simpa only [DigitSite.next, isZero, if_true] using stateS.pc, stateS.index⟩,
      ⟨valueT, by simpa only [DigitSite.next, isZero, if_true] using stateT.pc, stateT.index⟩⟩
  · let chosen : Fin 16 := ⟨digit e i.val, digit_bound _ _⟩
    have pcS : (digitBranch s).pc = base + 368#64 := by simpa only [DigitSite.next, isZero, if_false] using stateS.pc
    have pcT : (digitBranch t).pc = base + 368#64 := by simpa only [DigitSite.next, isZero, if_false] using stateT.pc
    have wrapS := headS.keeps_code left.wrapper
    have wrapT := headT.keeps_code right.wrapper
    have mulS := headS.keeps_code left.multiply
    have mulT := headT.keeps_code right.multiply
    obtain ⟨tail, tailCount, lastS, lastT⟩ := digit_product_paired stateS.value stateT.value chosen stateS.selected stateT.selected
      pcS pcT wrapS wrapT mulS mulT sp
    obtain ⟨_, _, valS, endS, indexS⟩ := multiply_digit_exact c stateS.value chosen stateS.selected pcS wrapS mulS
    obtain ⟨_, _, valT, endT, indexT⟩ := multiply_digit_exact d stateT.value chosen stateT.selected pcT wrapT mulT
    refine ⟨_, _, head ++ tail, ?_, headS.append lastS, headT.append lastT, ⟨valS, endS, indexS.trans stateS.index⟩,
      ⟨valT, endT, indexT.trans stateT.index⟩⟩
    rw [List.length_append, headCount, tailCount]

end Crypto.BlsFpPow.ARM64
