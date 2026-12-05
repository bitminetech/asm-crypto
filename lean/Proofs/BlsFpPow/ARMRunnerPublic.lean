import Proofs.BlsFpPow.ARMSquarePublic
import Proofs.BlsFpPow.ARMComputeDigitPublic
import Proofs.BlsFpPow.ARMLatchPublic
import Proofs.BlsFpPow.ARMRoundEntry

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)

structure SharedEntry {base : Word} (c d : Invocation base) : Prop where
  stack : c.cpu.sp = d.cpu.sp
  exponentPointer : (exponentArea c.cpu).base = (exponentArea d.cpu).base
  exponent : c.exponentWords.value = d.exponentWords.value

set_option maxRecDepth 16000 in
private theorem latch_round {base : Word} {c : Invocation base} {s t : State} {n : Nat} {i : Fin 96}
    (done : ComputedDigit c s t n) (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    let out := runDecoded roundLatch t
    out.status = .Running ∧ RoundEntry c out i.val n := by
  let out := runDecoded roundLatch t
  have advanced := round_progress t i (done.index.trans index)
  have active : out.status = .Running := advanced.2.2.2.trans done.value.frame.active
  have stack : out.sp = t.sp := latch_registers t .GE (-120#64) .sp (by decide)
  have dst : out.readReg64 .x19 = t.readReg64 .x19 := latch_registers t .GE (-120#64) .x19 (by decide)
  have exp : out.readReg64 .x20 = t.readReg64 .x20 := latch_registers t .GE (-120#64) .x20 (by decide)
  have accum := done.value.move advanced.2.2.1 stack active dst exp
  refine ⟨active, ⟨accum, ?_, ?_⟩⟩
  · have itsPC := advanced.1
    change out.pc = _ at itsPC
    change out.pc = _
    rw [itsPC, done.pc]
    by_cases finished : i.val = 0
    · simp [finished, BitVec.add_assoc]
    · have pos := Nat.pos_of_ne_zero finished
      simp only [finished, pos, if_true, if_false]
      bv_omega
  · intro next
    have count := advanced.2.1
    change out.readReg64 .x21 = _ at count
    rw [count, done.index, index]
    exact index_decreases _ (Nat.pos_of_ne_zero next)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem round_paired {base : Word} {c d : Invocation base} {s t : State} {left n : Nat}
    (a : RoundEntry c s left n) (b : RoundEntry d t left n) (positive : 0 < left) (fits : left ≤ 96)
    (wrapperS : (imageAt base .wrapper).CodeLoaded s.mem) (wrapperT : (imageAt base .wrapper).CodeLoaded t.mem)
    (multiplyS : (imageAt base .product).CodeLoaded s.mem) (multiplyT : (imageAt base .product).CodeLoaded t.mem)
    (shared : SharedEntry c d) :
    ∃ outS outT events, events.length ≤ 2286 ∧
      LinkedExecution (imageAt base) s events outS ∧ LinkedExecution (imageAt base) t events outT ∧
      RoundEntry c outS (left - 1) (appendDigit n (digit c.exponentWords.value (left - 1))) ∧
      RoundEntry d outT (left - 1) (appendDigit n (digit c.exponentWords.value (left - 1))) := by
  let i : Fin 96 := ⟨left - 1, by omega⟩
  have neq := Nat.ne_of_gt positive
  have pcS : s.pc = base + 280#64 := by simpa only [neq, if_false] using a.pc
  have pcT : t.pc = base + 280#64 := by simpa only [neq, if_false] using b.pc
  obtain ⟨squareS, squareT, firstEvents, firstCount, headS, headT, accumS, accumT, checkS, checkT, keepS, keepT⟩ :=
    four_squares_paired a.accum b.accum pcS pcT wrapperS wrapperT multiplyS multiplyT shared.stack
  have countS := keepS.trans (a.cursor neq)
  have countT := keepT.trans (b.cursor neq)
  have checkLeft : RoundDigit c squareS (n * 16) c.exponentWords.value i :=
    ⟨accumS, rfl, countS, checkS, headS.keeps_code wrapperS, headS.keeps_code multiplyS⟩
  have checkRight : RoundDigit d squareT (n * 16) c.exponentWords.value i :=
    ⟨accumT, shared.exponent.symm, countT, checkT, headT.keeps_code wrapperT, headT.keeps_code multiplyT⟩
  obtain ⟨beforeS, beforeT, middleEvents, middleCount, midS, midT, doneS, doneT⟩ :=
    compute_digit_paired checkLeft checkRight shared.stack shared.exponentPointer
  have nextS := latch_round (i := i) doneS countS
  have nextT := latch_round (i := i) doneT countT
  have beforeStack := doneS.value.frame.working.stack.trans
    ((congrArg (· - 912#64) shared.stack).trans doneT.value.frame.working.stack.symm)
  have beforeIndex := (doneS.index.trans countS).trans (doneT.index.trans countT).symm
  have frontS := headS.append midS
  have frontT := headT.append midT
  obtain ⟨lastEvents, lastCount, tailS, tailT⟩ := LatchSite.round.paired doneS.pc doneT.pc (frontS.keeps_code wrapperS)
    (frontT.keeps_code wrapperT) nextS.1 nextT.1 beforeStack beforeIndex
  refine ⟨_, _, (firstEvents ++ middleEvents) ++ lastEvents, ?_, frontS.append tailS, frontT.append tailT, nextS.2, nextT.2⟩
  simp only [List.length_append, firstCount, lastCount]
  omega

set_option maxRecDepth 18000 in
theorem rounds_paired {base : Word} {c d : Invocation base} {s t : State} (left n : Nat) (bound : left ≤ 96)
    (a : RoundEntry c s left n) (b : RoundEntry d t left n)
    (wrapperS : (imageAt base .wrapper).CodeLoaded s.mem) (wrapperT : (imageAt base .wrapper).CodeLoaded t.mem)
    (multiplyS : (imageAt base .product).CodeLoaded s.mem) (multiplyT : (imageAt base .product).CodeLoaded t.mem)
    (shared : SharedEntry c d) :
    let n := (digitsFromHigh c.exponentWords.value left).foldl appendDigit n
    ∃ outS outT events, events.length ≤ 2286 * left ∧
      LinkedExecution (imageAt base) s events outS ∧ LinkedExecution (imageAt base) t events outT ∧
      RoundEntry c outS 0 n ∧ RoundEntry d outT 0 n := by
  induction left generalizing s t n with
  | zero => exact ⟨s, t, [], by decide, .nil _ a.accum.frame.active, .nil _ b.accum.frame.active, a, b⟩
  | succ left ih =>
    obtain ⟨u, v, first, firstCount, startS, startT, stateS, stateT⟩ :=
      round_paired a b (by omega) bound wrapperS wrapperT multiplyS multiplyT shared
    rw [Nat.succ_sub_one] at stateS stateT
    obtain ⟨outS, outT, rest, restCount, endS, endT, valueS, valueT⟩ := ih _ (by omega) stateS stateT
      (startS.keeps_code wrapperS) (startT.keeps_code wrapperT) (startS.keeps_code multiplyS) (startT.keeps_code multiplyT)
    refine ⟨outS, outT, first ++ rest, ?_, startS.append endS, startT.append endT, valueS, valueT⟩
    rw [List.length_append]
    omega

end Crypto.BlsFpPow.ARM64
