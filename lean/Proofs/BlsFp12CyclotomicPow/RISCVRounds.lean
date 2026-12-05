import Proofs.BlsFp12CyclotomicPow.RISCVRoundControl

set_option autoImplicit false
set_option maxRecDepth 15000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp12Mul (values fromFp12)
open Crypto.BlsFp12CyclotomicSquare (InSubgroup)

structure LoopHead (start now : CPU) (i : Nat) : Prop where
  state : Running start now
  pc : now.pc = start.pc + 0xac#64
  index : now.reg 20#5 = BitVec.ofNat 64 i
  value : values now.mem (resultRegion start).base =
    fromFp12 (baseValue start ^ highBits (exponent start) (i + 1))

structure LoopDone (start now : CPU) : Prop where
  state : Running start now
  pc : now.pc = start.pc + 0xd0#64
  value : values now.mem (resultRegion start).base =
    fromFp12 (baseValue start ^ (exponent start).toNat)

def optionalProduct (start before : CPU) (i : Fin 64) (events : List (List Access)) : Prop :=
  if (exponent start).getLsbD i.val then CallTrace start before .multiply events
  else events = []

structure RoundTrace (start before : CPU) (i : Fin 64) (events : List (List Access)) : Prop where
  observed : ∃ (squared next : CPU) (squareEvents productEvents : List (List Access)),
    squared.pc = start.pc + 0xb4#64 ∧
    CallTrace start before .square squareEvents ∧
    (execute bitCode squared).pc = start.pc + (if (exponent start).getLsbD i.val then 0xc0#64 else 0xca#64) ∧
    optionalProduct start (execute bitCode squared) i productEvents ∧
    next.pc = start.pc + 0xca#64 ∧
    events = squareEvents ++ (observations bitCode squared ++
      (productEvents ++ observations (loopLatch false) next))

theorem low_round {base : Addr} (c : Invocation base) (s : CPU) (i : Fin 64)
    (head : LoopHead c.cpu s i.val) :
    ∃ out events, Path c.cpu s events out ∧
      (i.val = 0 → LoopDone c.cpu out) ∧ (∀ j, i.val = j + 1 → LoopHead c.cpu out j) ∧
      RoundTrace c.cpu s i events := by
  let b := baseValue c.cpu
  let x := b ^ highBits (exponent c.cpu) (i.val + 1)
  have member : InSubgroup b := c.subgroup
  obtain ⟨squared, squareEvents, squarePath, sq, squareTrace⟩ := round_call c s .square x head.state head.pc head.value
    (fun _ => subgroup_powers b member _)
  obtain ⟨testPath, testedReady, testedMem, testedIndex, testedPC⟩ :=
    bit_run c squared sq.state sq.pc i (sq.idx.trans head.index)
  let tested := execute bitCode squared
  have sameIndex : tested.reg 20#5 = BitVec.ofNat 64 i.val := testedIndex.trans (sq.idx.trans head.index)
  have testedValue : values tested.mem (resultRegion c.cpu).base = fromFp12 x.cyclotomicSquare := by
    rw [testedMem]
    exact sq.value
  have corrected : round b x ((exponent c.cpu).getLsbD i.val) = b ^ highBits (exponent c.cpu) i.val :=
    round_correct b member (exponent c.cpu) i.val
  obtain ⟨next, productEvents, productPath, nextState, nextPC, nextIndex, nextValue, productTrace⟩ :
      ∃ next events, Path c.cpu tested events next ∧ Running c.cpu next ∧
        next.pc = c.cpu.pc + 0xca#64 ∧ next.reg 20#5 = BitVec.ofNat 64 i.val ∧
        values next.mem (resultRegion c.cpu).base = fromFp12 (b ^ highBits (exponent c.cpu) i.val) ∧ optionalProduct c.cpu tested i events := by
    cases bit : (exponent c.cpu).getLsbD i.val with
    | false =>
      rw [bit] at testedPC corrected
      exact ⟨tested, [], .nil _, testedReady, testedPC, sameIndex,
        testedValue.trans (congrArg fromFp12 corrected), by simp only [optionalProduct, bit, Bool.false_eq_true, if_false]⟩
    | true =>
      rw [bit] at testedPC corrected
      obtain ⟨out, events, path, done, mulTrace⟩ := round_call c tested .multiply x.cyclotomicSquare
        testedReady testedPC testedValue (by intro h; cases h)
      exact ⟨out, events, path, done.state, done.pc, done.idx.trans sameIndex,
        done.value.trans (congrArg fromFp12 corrected), by simpa only [optionalProduct, bit, if_true] using mulTrace⟩
  obtain ⟨latchPath, latchState, latchMem, latchIndex, latchPC⟩ :=
    latch_run c next nextState false nextPC i nextIndex
  let out := execute (loopLatch false) next
  have val : values out.mem (resultRegion c.cpu).base = fromFp12 (b ^ highBits (exponent c.cpu) i.val) := by
    rw [latchMem]
    exact nextValue
  refine ⟨out, _, squarePath.append (testPath.append (productPath.append latchPath)), ?_, ?_, ?_⟩
  · intro zero
    refine ⟨latchState, by simpa [latchTarget, zero] using latchPC, ?_⟩
    rw [val, zero, prefix_zero]
  · intro j hj
    have positive : i.val ≠ 0 := by omega
    refine ⟨latchState, by simpa [latchTarget, positive] using latchPC, ?_, by simpa only [hj] using val⟩
    rw [latchIndex, hj, BitVec.ofNat_add]
    bv_omega
  · exact ⟨squared, next, squareEvents, productEvents, sq.pc, squareTrace, testedPC, productTrace, nextPC, rfl⟩

theorem finish_low_bits {base : Addr} (c : Invocation base) (s : CPU) (i : Nat) (fits : i < 64)
    (head : LoopHead c.cpu s i) :
    ∃ out events, Path c.cpu s events out ∧ LoopDone c.cpu out := by
  induction i generalizing s with
  | zero =>
    obtain ⟨out, events, run, done, _⟩ := low_round c s ⟨0, fits⟩ head
    exact ⟨out, events, run, done rfl⟩
  | succ i ih =>
    obtain ⟨mid, first, begin, _, rest, _⟩ := low_round c s ⟨i + 1, fits⟩ head
    obtain ⟨out, last, run, done⟩ := ih mid (by omega) (rest i rfl)
    exact ⟨out, first ++ last, begin.append run, done⟩

end Crypto.BlsFp12CyclotomicPow.RISCV64
