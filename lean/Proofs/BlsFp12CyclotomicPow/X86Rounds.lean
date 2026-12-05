import Proofs.BlsFp12CyclotomicPow.X86Latch
import Proofs.BlsFp12CyclotomicPow.X86BitTest

set_option autoImplicit false
set_option maxRecDepth 15000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.BlsFp12Mul (values fromFp12)
open Crypto.BlsFp12CyclotomicSquare (InSubgroup)

structure LoopHead (start now : Cpu) (i : Nat) : Prop where
  state : Running start now
  pc : now.rip = start.rip + 0x63c#64
  index : now.regs.get .r13 = BitVec.ofNat 64 i
  value : values (byteView now.mem) (resultRegion start).base =
    fromFp12 (baseValue start ^ highBits (exponent start) (i + 1))

structure LoopDone (start now : Cpu) : Prop where
  state : Running start now
  pc : now.rip = start.rip + 0x669#64
  value : values (byteView now.mem) (resultRegion start).base =
    fromFp12 (baseValue start ^ (exponent start).toNat)

private theorem after_test {base : Val} (c : Invocation base) {s t : Cpu} {i : Fin 64}
    (initial : Running c.cpu s) (test : TestResult c.cpu s t i) : Running c.cpu t :=
  ⟨initial.context.of_mem_eq test.memory, test.live,
    ⟨(test.saved 0).trans initial.pointers.output, (test.saved 1).trans initial.pointers.operand,
      (test.saved 2).trans initial.pointers.word, test.sp.trans initial.pointers.stack⟩⟩

def optionalProduct (start before out : Cpu) (i : Fin 64) (events : List Event) : Prop :=
  if (exponent start).getLsbD i.val then CallTrace start before out .multiply events
  else events = [] ∧ out = before

structure RoundTrace (start before : Cpu) (i : Fin 64) (events : List Event) : Prop where
  observed : ∃ (squared next : Cpu) (squareEvents productEvents : List Event),
    squared.rip = start.rip + 0x647#64 ∧ squared.ms = none ∧ squared.regs.get .r13 = BitVec.ofNat 64 i.val ∧
    CallTrace start before squared .square squareEvents ∧
    (Crypto.ChaCha20.X86_64.execute bitTest squared).ms = none ∧
    (Crypto.ChaCha20.X86_64.execute bitTest squared).rip = start.rip +
      (if (exponent start).getLsbD i.val then 0x654#64 else 0x663#64) ∧
    optionalProduct start (Crypto.ChaCha20.X86_64.execute bitTest squared) next i productEvents ∧
    events = squareEvents ++ ((observations testArgs squared ++
      [(start.rip + 0x64d#64, shiftExponent, []), (start.rip + 0x650#64, lowBit, []),
        (start.rip + 0x652#64, skipMultiply, [])]) ++
      (productEvents ++ [(start.rip + 0x663#64, decrement, []),
        (start.rip + 0x667#64, latchInstruction false, [])]))

theorem low_round {base : Val} (c : Invocation base) (s : Cpu) (i : Fin 64)
    (head : LoopHead c.cpu s i.val) :
    ∃ out events, Path c.cpu c.authority s events out ∧
      (i.val = 0 → LoopDone c.cpu out) ∧ (∀ j, i.val = j + 1 → LoopHead c.cpu out j) ∧
      RoundTrace c.cpu s i events := by
  let b := baseValue c.cpu
  let x := b ^ highBits (exponent c.cpu) (i.val + 1)
  have member : InSubgroup b := c.subgroup
  obtain ⟨squared, e0, p0, sq, squareTrace⟩ := round_call c s .square i x head.state head.pc head.index head.value
    (fun _ => subgroup_powers b member _)
  obtain ⟨p1, view⟩ := test_run c squared i (sq.state.context.placed c) sq.pc sq.state.live sq.count sq.state.pointers.word
  let tested := Crypto.ChaCha20.X86_64.execute bitTest squared
  have testedState := after_test c sq.state view
  have sameIndex : tested.regs.get .r13 = BitVec.ofNat 64 i.val := (view.saved 3).trans sq.count
  have testedValue : values (byteView tested.mem) (resultRegion c.cpu).base = fromFp12 x.cyclotomicSquare := by
    rw [view.memory]
    exact sq.result
  have corrected : round b x ((exponent c.cpu).getLsbD i.val) = b ^ highBits (exponent c.cpu) i.val :=
    round_correct b member (exponent c.cpu) i.val
  obtain ⟨next, e2, p2, nextState, nextPC, nextCounter, nextValue, productTrace⟩ :
      ∃ next e2, Path c.cpu c.authority tested e2 next ∧ Running c.cpu next ∧
        next.rip = c.cpu.rip + 0x663#64 ∧ next.regs.get .r13 = BitVec.ofNat 64 i.val ∧
        values (byteView next.mem) (resultRegion c.cpu).base = fromFp12 (b ^ highBits (exponent c.cpu) i.val) ∧
        optionalProduct c.cpu tested next i e2 := by
    cases bit : (exponent c.cpu).getLsbD i.val with
    | false =>
      have control := view.pc
      rw [bit] at control
      have math : x.cyclotomicSquare = b ^ highBits (exponent c.cpu) i.val := by
        rw [bit] at corrected
        exact corrected
      exact ⟨tested, [], .nil _, testedState, control, sameIndex, testedValue.trans (congrArg fromFp12 math), by simp only [optionalProduct, bit, Bool.false_eq_true, if_false, and_self]⟩
    | true =>
      have control := view.pc
      rw [bit] at control
      obtain ⟨out, em, pm, done, multiplyTrace⟩ := round_call c tested .multiply i x.cyclotomicSquare
        testedState control sameIndex testedValue (by intro h; cases h)
      have math : x.cyclotomicSquare * b = b ^ highBits (exponent c.cpu) i.val := by
        rw [bit] at corrected
        exact corrected
      exact ⟨out, em, pm, done.state, done.pc, done.count, done.result.trans (congrArg fromFp12 math), by simpa only [optionalProduct, bit, if_true] using multiplyTrace⟩
  obtain ⟨p3, latch⟩ := latch_run c next i false nextState nextPC nextCounter
  let out := Crypto.ChaCha20.X86_64.execute (latchCode false) next
  have val : values (byteView out.mem) (resultRegion c.cpu).base = fromFp12 (b ^ highBits (exponent c.cpu) i.val) := by
    rw [latch.memory]
    exact nextValue
  refine ⟨out, _, p0.append (p1.append (p2.append p3)), ?_, ?_, ?_⟩
  · intro zero
    refine ⟨latch.state, by simpa [exitOrLoop, zero] using latch.pc, ?_⟩
    rw [val, zero, prefix_zero]
  · intro j hj
    have positive : i.val ≠ 0 := by omega
    refine ⟨latch.state, by simpa [exitOrLoop, positive] using latch.pc, ?_, by simpa only [hj] using val⟩
    rw [latch.counter, hj, BitVec.ofNat_add]
    bv_omega
  · exact ⟨squared, next, e0, e2, sq.pc, sq.state.live, sq.count, squareTrace, view.live, view.pc, productTrace, rfl⟩

theorem finish_low_bits {base : Val} (c : Invocation base) (s : Cpu) (i : Nat) (fits : i < 64)
    (head : LoopHead c.cpu s i) :
    ∃ out events, Path c.cpu c.authority s events out ∧ LoopDone c.cpu out := by
  induction i generalizing s with
  | zero =>
    obtain ⟨out, events, run, done, _⟩ := low_round c s ⟨0, fits⟩ head
    exact ⟨out, events, run, done rfl⟩
  | succ i ih =>
    obtain ⟨mid, first, begin, _, rest, _⟩ := low_round c s ⟨i + 1, fits⟩ head
    obtain ⟨out, last, run, done⟩ := ih mid (by omega) (rest i rfl)
    exact ⟨out, first ++ last, begin.append run, done⟩

end Crypto.BlsFp12CyclotomicPow.X86_64
