import Proofs.BlsFp12CyclotomicPow.ARMRound
import Proofs.BlsFp12CyclotomicPow.ARMChildTrace
import Proofs.BlsFp12CyclotomicPow.ARMControlTrace

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4100000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem observations_count (ops : List Arm64.Instr) (s : Arm64.State) :
    (decodedEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i is ih => simp only [decodedEvents, List.length_cons, ih]

theorem Observe.OptionalMultiply.counter {base : Word} {c : Invocation base} {s out : Arm64.State}
    {bit : Bool} {events : List InstructionObservation} (path : Observe.OptionalMultiply c s bit out events) :
    out.readReg64 .x22 = s.readReg64 .x22 := by
  cases path with
  | skip eq _ _ => exact eq
  | take h _ _ _ r => exact r.counter.trans h.counter

theorem Observe.OptionalMultiply.latch_site {base : Word} {c : Invocation base} {s out : Arm64.State}
    {bit : Bool} {events : List InstructionObservation} (path : Observe.OptionalMultiply c s bit out events)
    (pc : s.pc = base + if bit then 288#64 else 308#64) : out.pc = base + 336#64 := by
  cases path with
  | skip _ site _ => exact site
  | take h _ _ _ r => rfl

theorem Observe.OptionalMultiply.stack {base : Word} {c : Invocation base} {s out : Arm64.State}
    {bit : Bool} {events : List InstructionObservation} (path : Observe.OptionalMultiply c s bit out events)
    (sp : s.sp = (scratch c.cpu).base) : out.sp = (scratch c.cpu).base := by
  cases path with
  | skip _ _ st => exact st
  | take h _ _ _ r => exact r.sp.trans h.ready.stack

theorem Observe.OptionalMultiply.public_trace {base : Word} {c d : Invocation base} {s t outS outT : Arm64.State}
    {bit : Bool} {a b : List InstructionObservation} (pub : SamePublic c.cpu d.cpu)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (left : Observe.OptionalMultiply c s bit outS a) (right : Observe.OptionalMultiply d t bit outT b) :
    a = b := by
  cases left with
  | skip =>
    cases right with
    | skip => rw [pc, sp, positiveEvents, positiveEvents, pub.result, scratch_base, scratch_base, pub.stack]
  | take d1 child1 view1 trace1 ret1 =>
    cases right with
    | take d2 child2 view2 trace2 ret2 =>
      rw [multiply_dispatch_public pc sp d1 d2, multiply_trace_agrees pub d1 d2 child1 child2 view1 view2 trace1 trace2, scratch_base, scratch_base, pub.stack]

theorem round_public {base : Word} {c d : Invocation base} {s t outS outT : Arm64.State}
    {n : Nat} {a b : List InstructionObservation} (pub : SamePublic c.cpu d.cpu)
    (leftStart : LoopHead c s n) (rightStart : LoopHead d t n)
    (left : Observe.Round c s outS n a) (right : Observe.Round d t outT n b) : a = b := by
  obtain ⟨entryC, squareOutC, testedC, midC, callEventsC, squareEventsC, testEventsC, mulEventsC,
    lastEventsC, childC, dispatchC, cpuC, traceC, retC, testC, optionalC, latchC, rfl⟩ := left.stages
  obtain ⟨entryD, squareOutD, testedD, midD, callEventsD, squareEventsD, testEventsD, mulEventsD,
    lastEventsD, childD, dispatchD, cpuD, traceD, retD, testD, optionalD, latchD, rfl⟩ := right.stages
  have frame : (scratch c.cpu).base = (scratch d.cpu).base := by simp only [scratch_base, pub.stack]
  have call : callEventsC = callEventsD := square_dispatch_public
    (leftStart.pc.trans rightStart.pc.symm)
    (leftStart.regs.stack.trans (frame.trans rightStart.regs.stack.symm)) dispatchC dispatchD
  have sq : squareEventsC = squareEventsD := square_trace_agrees pub dispatchC dispatchD childC childD cpuC cpuD traceC traceD
  have counterC : squareOutC.readReg64 .x22 = BitVec.ofNat 64 n :=
    retC.counter.trans (dispatchC.counter.trans leftStart.counter)
  have counterD : squareOutD.readReg64 .x22 = BitVec.ofNat 64 n :=
    retD.counter.trans (dispatchD.counter.trans rightStart.counter)
  have nBound := leftStart.range
  have short : n < 2^64 := by omega
  have bounded (r : Arm64.State) (cnt : r.readReg64 .x22 = BitVec.ofNat 64 n) :
      (r.readReg64 .x22).toNat < 64 := by
    rw [cnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt short]
    exact nBound
  have test : testEventsC = testEventsD := by
    rw [testC.trace, testD.trace, test_trace _ (bounded _ counterC), test_trace _ (bounded _ counterD)]
    have samePC := (retC.pc.trans dispatchC.link).trans (retD.pc.trans dispatchD.link).symm
    have sameSp := (retC.sp.trans dispatchC.ready.stack).trans (frame.trans (retD.sp.trans dispatchD.ready.stack).symm)
    have sameExp : squareOutC.readReg64 .x21 = squareOutD.readReg64 .x21 := (retC.registers 4).trans (dispatchC.regs.exp.trans
      (pub.exponentWord.trans ((retD.registers 4).trans dispatchD.regs.exp).symm))
    rw [quiet, quiet, samePC, sameSp, sameExp, counterC, counterD]
  have shareBit : (exponent c.cpu).getLsbD n = (exponent d.cpu).getLsbD n := congrArg (fun e : Word => e.getLsbD n) pub.exponentWord
  have testPC : testedC.pc = testedD.pc := by rw [testC.pc, testD.pc, shareBit]
  have testSp : testedC.sp = testedD.sp := testC.regs.stack.trans (frame.trans testD.regs.stack.symm)
  have equalMul : mulEventsC = mulEventsD :=
    Observe.OptionalMultiply.public_trace pub testPC testSp optionalC (shareBit.symm ▸ optionalD)
  have midCounterC := optionalC.counter.trans (testC.counter.trans counterC)
  have midCounterD := optionalD.counter.trans (testD.counter.trans counterD)
  have tail : lastEventsC = lastEventsD := by
    rw [latchC.trace, latchD.trace, latch_trace _ (bounded _ midCounterC), latch_trace _ (bounded _ midCounterD)]
    have midPcC := optionalC.latch_site testC.pc
    have midPcD := optionalD.latch_site testD.pc
    have midSpC := optionalC.stack testC.regs.stack
    have midSpD := optionalD.stack testD.regs.stack
    rw [quiet, quiet, midPcC, midPcD, midSpC, midSpD, frame, midCounterC, midCounterD]
  rw [call, sq, test, equalMul, tail]

def maxRound : Nat :=
  3 + BlsFp12CyclotomicSquareStandard.ARM64.instructionBound + 2 + 362 + BlsFp12MulStandard.ARM64.instructionBound + 2

theorem count_optional {base : Word} {c : Invocation base} {s out : Arm64.State}
    {bit : Bool} {events : List InstructionObservation} (path : Observe.OptionalMultiply c s bit out events) :
    events.length ≤ 362 + BlsFp12MulStandard.ARM64.instructionBound := by
  cases path with
  | skip =>
    have len (pc sp src dst : Word) (n : Nat) : (moveSeries pc sp src dst n).length = 5 * n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [moveSeries, List.length_append, ih, Nat.mul_succ]; rfl
    simp only [positiveEvents, List.length_append, len]
    exact Nat.le_add_right 362 _
  | take dispatch _ _ observed _ =>
    have b := observed.bound
    simp only [List.length_append, dispatch.observation, observations_count, List.length_singleton]
    rw [show multiplyArgs.length = 3 from rfl]
    omega

theorem count_round {base : Word} {c : Invocation base} {s out : Arm64.State} {n : Nat}
    {events : List InstructionObservation} (t : Observe.Round c s out n events) :
    events.length ≤ maxRound := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call, _, square, _, test, mul, last, rfl⟩ := t.stages
  have optional := count_optional mul
  simp only [maxRound, List.length_append, call.observation, observations_count, List.length_singleton,
    test.length, last.length]
  rw [show squareArgs.length = 2 from rfl]
  have b := square.bound
  omega

theorem iterations_public {base : Word} {c d : Invocation base} {n : Nat}
    {s t outS outT : Arm64.State} {a b : List InstructionObservation}
    (same : SamePublic c.cpu d.cpu)
    (left : Observe.Iterations c n s outS a) (right : Observe.Iterations d n t outT b) : a = b := by
  induction left generalizing t outT b with
  | last hs leftTrace =>
    cases right with
    | last ht rightTrace => exact round_public same hs ht leftTrace rightTrace
  | more hs leftTrace _ ih =>
    cases right with
    | more ht rightTrace tail => rw [round_public same hs ht leftTrace rightTrace, ih tail]

theorem count_iterations {base : Word} {c : Invocation base} {n : Nat}
    {s t : Arm64.State} {events : List InstructionObservation}
    (path : Observe.Iterations c n s t events) : events.length ≤ (n + 1) * maxRound := by
  induction path with
  | last _ round => simpa using count_round round
  | @more n _ _ _ _ _ _ round _ ih =>
    rw [List.length_append, Nat.succ_mul]
    simpa [Nat.add_comm] using Nat.add_le_add (count_round round) ih

end Crypto.BlsFp12CyclotomicPow.ARM64
