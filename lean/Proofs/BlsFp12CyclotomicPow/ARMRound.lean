import Proofs.BlsFp12CyclotomicPow.ARMPositive
import Proofs.BlsFp12CyclotomicPow.ARMTestLatch
import Proofs.BlsFp12CyclotomicPow.ARMMultiplyRun

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul (values fromFp12)
open Crypto.ChaCha20.ARM64 (execute)
open EthLib.Cryptography.Bls (Fp12)

theorem LoopRegisters.after_call {base : Word} {c : Invocation base} {s out : Arm64.State}
    (regs : LoopRegisters c s) (ret : CallReturn s out) (spill : SavesFrame c s out) : LoopRegisters c out where
  dst := (ret.registers 2).trans regs.dst
  src := (ret.registers 3).trans regs.src
  exp := (ret.registers 4).trans regs.exp
  stack := ret.sp.trans regs.stack
  aligned := by rw [ret.sp]; exact regs.aligned
  stackAligned := by unfold Arm64.State.spAligned; rw [ret.sp]; exact regs.stackAligned
  live := ret.live
  saved := regs.saved.trans spill
  platform := regs.platform.trans ⟨ret.platform.1, ret.platform.2.1, ret.platform.2.2.1, ret.platform.2.2.2⟩

theorem CallReturn.counter {s out : Arm64.State} (ret : CallReturn s out) :
    out.readReg64 .x22 = s.readReg64 .x22 := ret.registers 5

def resultValue {base : Word} (c : Invocation base) (s : Arm64.State) (a : Fp12) :=
  values s.mem (resultRegion c.cpu).base = fromFp12 a

structure LoopHead {base : Word} (c : Invocation base) (s : Arm64.State) (n : Nat) : Prop where
  pc : s.pc = base + 556#64
  regs : LoopRegisters c s
  counter : s.readReg64 .x22 = BitVec.ofNat 64 n
  range : n < 64
  accumulator : resultValue c s (baseValue c ^ highBits (exponent c.cpu) (n + 1))

structure LoopDone {base : Word} (c : Invocation base) (s : Arm64.State) : Prop where
  pc : s.pc = base + 600#64
  regs : LoopRegisters c s
  accumulator : resultValue c s (baseValue c ^ (exponent c.cpu).toNat)

namespace Observe
open Crypto.BlsFp12Mul.ARM64 (view)

inductive OptionalMultiply {base : Word} (c : Invocation base) (s : Arm64.State) :
    Bool → Arm64.State → List InstructionObservation → Prop where
  | skip : OptionalMultiply c s false s []
  | take {entry out native : Arm64.State} {head tail : List InstructionObservation}
      (dispatch : MultiplyDispatch c s entry head)
      (child : BlsFp12Mul.ARM64.Invocation (multiplyBase base))
      (cpu : child.cpu = view (BlsFp12Mul.ARM64.parameters (multiplyBase base) entry) entry)
      (observed : BlsFp12Mul.ARM64.Transcript (multiplyBase base) child.cpu native tail)
      (returned : CallReturn entry out) :
      OptionalMultiply c s true out (head ++ tail)

structure Round {base : Word} (c : Invocation base) (s out : Arm64.State) (n : Nat) (events : List InstructionObservation) : Prop where
  stages : ∃ entry squared native tested middle : Arm64.State,
    ∃ callEvents squareEvents testEvents mulEvents lastEvents : List InstructionObservation,
    ∃ square : BlsFp12CyclotomicSquare.ARM64.Invocation (squareBase base),
      SquareDispatch c s entry callEvents ∧
      square.cpu = view (BlsFp12CyclotomicSquare.ARM64.parameters (squareBase base) entry) entry ∧
      BlsFp12CyclotomicSquare.ARM64.Transcript (squareBase base) square.cpu native squareEvents ∧
      CallReturn entry squared ∧
      BitTest c squared tested ((exponent c.cpu).getLsbD n) testEvents ∧
      OptionalMultiply c tested ((exponent c.cpu).getLsbD n) middle mulEvents ∧
      LatchResult c middle out lastEvents ∧
      events = (((callEvents ++ squareEvents) ++ testEvents) ++ mulEvents) ++ lastEvents

end Observe

structure RoundResult {base : Word} (c : Invocation base) (s out : Arm64.State) (n : Nat)
    (events : List InstructionObservation) : Prop where
  run : LinkedExecution base s events out
  pc : out.pc = base + if n = 0 then 600#64 else 556#64
  regs : LoopRegisters c out
  counter : out.readReg64 .x22 = BitVec.ofNat 64 n - 1#64
  accumulator : resultValue c out (baseValue c ^ highBits (exponent c.cpu) n)
  trace : Observe.Round c s out n events

theorem low_round {base : Word} {c : Invocation base} {s : Arm64.State} {n : Nat}
    (ctx : Context c s) (h : LoopHead c s n) :
    ∃ out events, RoundResult c s out n events := by
  let acc := baseValue c ^ highBits (exponent c.cpu) (n + 1)
  let squareState := execute squareCall (runDecoded squareArgs s)
  have boundedWord : n < 2^64 := by have := h.range; omega
  obtain ⟨dispatchEvents, dispatch⟩ := dispatch_square ctx h.regs h.pc
  have readyAcc : resultValue c squareState acc := by
    unfold resultValue
    rw [dispatch.memory]
    exact h.accumulator
  have member : BlsFp12CyclotomicSquare.InSubgroup acc := subgroup_powers _ c.subgroup _
  obtain ⟨squared, squareEvents, squareRun, squareRet, squareFrame, squareAcc, squareChild, squareNative, squareCpu, squareTrace⟩ :=
    run_square c (ctx.advance dispatch.run) dispatch.ready acc readyAcc member
  have sqPath := dispatch.run.append squareRun
  have sqContext := ctx.advance sqPath
  have sqRegs := dispatch.regs.after_call squareRet squareFrame
  have sqPc := squareRet.pc.trans dispatch.link
  have sqCounter : squared.readReg64 .x22 = BitVec.ofNat 64 n :=
    squareRet.counter.trans (dispatch.counter.trans h.counter)
  have sqRange : (squared.readReg64 .x22).toNat < 64 := by
    rw [sqCounter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt boundedWord]
    exact h.range
  let tested := runDecoded [testBit, skipMultiply] squared
  obtain ⟨testEvents, test⟩ := test_exponent_bit sqContext sqRegs sqPc sqRange
  let bit := (exponent c.cpu).getLsbD n
  have branch : tested.pc = base + if bit then 576#64 else 592#64 := by
    have hpc := test.pc
    rwa [sqCounter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt boundedWord] at hpc
  have testedAcc : resultValue c tested acc.cyclotomicSquare := by
    unfold resultValue
    rw [test.memory]
    exact squareAcc
  have prelude := sqPath.append test.run
  have mid : ∃ out events, LinkedExecution base tested events out ∧ LoopRegisters c out ∧
      out.pc = base + 592#64 ∧ out.readReg64 .x22 = BitVec.ofNat 64 n ∧
      resultValue c out (round (baseValue c) acc bit) ∧ Observe.OptionalMultiply c tested bit out events := by
    cases hbit : bit
    · exact ⟨tested, [], .nil _ test.regs.live, test.regs, by simpa [hbit] using branch,
        test.counter.trans sqCounter, by simpa [round, hbit] using testedAcc, .skip⟩
    · have pc : tested.pc = base + 576#64 := by simpa [hbit] using branch
      let child := execute multiplyCall (runDecoded multiplyArgs tested)
      obtain ⟨prepareEvents, prepared⟩ := dispatch_multiply (ctx.advance prelude) test.regs pc
      have current : resultValue c child acc.cyclotomicSquare := by
        unfold resultValue
        rw [prepared.memory]
        exact testedAcc
      obtain ⟨multiplied, mulEvents, mulPath, mulReturned, mulFrame, mulValue, mulChild, mulNative, mulCpu, mulTrace⟩ :=
        run_multiply c ((ctx.advance prelude).advance prepared.run) prepared.ready _ current
      exact ⟨multiplied, prepareEvents ++ mulEvents, prepared.run.append mulPath,
        prepared.regs.after_call mulReturned mulFrame, mulReturned.pc.trans prepared.link,
        mulReturned.counter.trans (prepared.counter.trans (test.counter.trans sqCounter)),
        by simpa [round, hbit, baseValue] using mulValue, .take prepared mulChild mulCpu mulTrace mulReturned⟩
  obtain ⟨middle, mulEvents, middlePath, middleRegs, middlePc, middleCounter, roundValue, mulObserved⟩ := mid
  have publicBit : BitTest c squared tested bit testEvents := by
    have count : (squared.readReg64 .x22).toNat = n := by
      rw [sqCounter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt boundedWord]
    simpa only [count] using test
  have middleRange : (middle.readReg64 .x22).toNat < 64 := by
    rw [middleCounter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt boundedWord]
    exact h.range
  obtain ⟨lastEvents, latchStep⟩ := finish_round (ctx.advance (prelude.append middlePath)) middleRegs middlePc middleRange
  have zero : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
    constructor
    · intro eq
      have equal := congrArg BitVec.toNat eq
      change n % (2^64) = 0 at equal
      rwa [Nat.mod_eq_of_lt boundedWord] at equal
    · rintro rfl
      rfl
  refine ⟨_, _, (prelude.append middlePath).append latchStep.run, ?_, latchStep.regs,
    latchStep.counter.trans (congrArg (· - 1#64) middleCounter), ?_, ?_⟩
  · simpa only [middleCounter, zero] using latchStep.pc
  · unfold resultValue at *
    rw [latchStep.memory]
    exact roundValue.trans (congrArg fromFp12 (round_correct _ c.subgroup _ n))
  · exact ⟨squareState, squared, squareNative, tested, middle, dispatchEvents, squareEvents,
      testEvents, mulEvents, lastEvents, squareChild, dispatch, squareCpu, squareTrace,
      squareRet, publicBit, mulObserved, latchStep, rfl⟩

namespace Observe

inductive Iterations {base : Word} (c : Invocation base) :
    Nat → Arm64.State → Arm64.State → List InstructionObservation → Prop where
  | last {s out : Arm64.State} {events : List InstructionObservation}
      (head : LoopHead c s 0) (round : Round c s out 0 events) :
      Iterations c 0 s out events
  | more {n : Nat} {s next out : Arm64.State} {left right : List InstructionObservation}
      (head : LoopHead c s (n + 1)) (round : Round c s next (n + 1) left)
      (rest : Iterations c n next out right) :
      Iterations c (n + 1) s out (left ++ right)

end Observe

theorem finish_low_bits {base : Word} {c : Invocation base} {s : Arm64.State} {n : Nat}
    (ctx : Context c s) (head : LoopHead c s n) :
    ∃ out events, LinkedExecution base s events out ∧ LoopDone c out ∧ Observe.Iterations c n s out events := by
  induction n generalizing s with
  | zero =>
    obtain ⟨out, events, turn⟩ := low_round ctx head
    exact ⟨out, events, turn.run, ⟨by simpa using turn.pc, turn.regs,
      by simpa only [prefix_zero] using turn.accumulator⟩, .last head turn.trace⟩
  | succ n ih =>
    obtain ⟨middle, events, turn⟩ := low_round ctx head
    have count : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have next : LoopHead c middle n := ⟨by simpa using turn.pc, turn.regs,
      turn.counter.trans count, by have := head.range; omega, turn.accumulator⟩
    obtain ⟨out, tail, run, ready, seen⟩ := ih (ctx.advance turn.run) next
    exact ⟨out, events ++ tail, turn.run.append run, ready, .more head turn.trace seen⟩

end Crypto.BlsFp12CyclotomicPow.ARM64
