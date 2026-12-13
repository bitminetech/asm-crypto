import Proofs.KzgShiftVals.ARMLoop
import Proofs.KzgShiftVals.ARMPhaseTrace

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

structure SamePublic {base : Word} (c d : Invocation base) : Prop where
  n : c.n = d.n
  stack : c.cpu.sp = d.cpu.sp
  values : c.cpu.readReg64 .x0 = d.cpu.readReg64 .x0
  countPointer : c.cpu.readReg64 .x1 = d.cpu.readReg64 .x1
  factor : c.cpu.readReg64 .x2 = d.cpu.readReg64 .x2
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr

private theorem compare_observations (s : State) :
    decodedEvents testIndex s =
      [InstructionObservation.mk s.pc (s.pc + 4#64) s.sp s.sp [], InstructionObservation.mk (s.pc + 4#64) (tested s).pc s.sp s.sp []] := by
  have statusIndependent : (tested s).sp = s.sp := tested_stack s
  simp only [testIndex, decodedEvents, instructionObservation, dataAccesses]
  change [InstructionObservation.mk s.pc (s.pc + 4#64) s.sp s.sp [], InstructionObservation.mk (s.pc + 4#64) (tested s).pc s.sp (tested s).sp []] = _
  rw [statusIndependent]

theorem test_trace {base : Word} {c d : Invocation base} {s t : State} {i : Nat}
    (same : SamePublic c d) (left : LoopAt c s i) (right : LoopAt d t i) (stack : s.sp = t.sp) :
    decodedEvents testIndex s = decodedEvents testIndex t := by
  rw [compare_observations, compare_observations, tested_site left, tested_site right, left.pc, right.pc, stack, same.n]

theorem test_walk {base : Word} {c : Invocation base} {s : State} {i : Nat} (loop : LoopAt c s i) :
    LinkedExecution (imageAt base) s (decodedEvents testIndex s) (tested s) := by
  have site : s.pc = base + BitVec.ofNat 64 72 := loop.pc
  obtain ⟨events, replay, path⟩ := wrapper_fragment fragments_checked.2.2.1 site (loop.loaded .shift)
    ((tested_live s).trans loop.live)
  exact replay.decoded_events ▸ path

private theorem latch_trace {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents nextIndex s = decodedEvents nextIndex t := by
  change
    [InstructionObservation.mk s.pc (s.pc + 4#64) s.sp s.sp [], InstructionObservation.mk (s.pc + 4#64) (s.pc + 4#64 + (-80#64)) s.sp s.sp []] =
    [InstructionObservation.mk t.pc (t.pc + 4#64) t.sp t.sp [], InstructionObservation.mk (t.pc + 4#64) (t.pc + 4#64 + (-80#64)) t.sp t.sp []]
  rw [pc, stack]

private theorem latch_walk {base : Word} {s : State} (site : s.pc = base + 148#64)
    (loaded : (imageAt base .shift).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents nextIndex s) (advanced s) := by
  have done : (advanced s).status = .Running := by rw [advance_effect]; exact live
  obtain ⟨events, replay, path⟩ := wrapper_fragment fragments_checked.2.2.2.2.2.2.2.2.2.1 site loaded done
  exact replay.decoded_events ▸ path

theorem same_stack {base : Word} {c d : Invocation base} {s t : State} {i : Nat}
    (same : SamePublic c d) (left : LoopAt c s i) (right : LoopAt d t i) : s.sp = t.sp :=
  left.stack.trans ((congrArg (· - 160#64) same.stack).trans right.stack.symm)

theorem iteration_paired {base : Word} {c d : Invocation base} {s t : State} {i : Nat}
    (same : SamePublic c d) (left : LoopAt c s i) (right : LoopAt d t i) (more : i < c.n) :
    ∃ u v trace, trace.length = 459 ∧
      LinkedExecution (imageAt base) s trace u ∧ LinkedExecution (imageAt base) t trace v ∧
      LoopAt c u (i + 1) ∧ LoopAt d v (i + 1) := by
  have continueT : i < d.n := same.n ▸ more
  have stack := same_stack same left right
  have testS := test_walk left
  have testT := test_walk right
  have sameTest := test_trace same left right stack
  obtain ⟨firstS, a, valueS⟩ := value_phase left more
  obtain ⟨firstT, b, valueT⟩ := value_phase right continueT
  have leftPC : (tested s).pc = base + 80#64 := by rw [tested_site left, if_pos more]
  have rightPC : (tested t).pc = base + 80#64 := by rw [tested_site right, if_pos continueT]
  have testedSP : (tested s).sp = (tested t).sp := by rw [tested_stack, tested_stack, stack]
  have array : (tested s).readReg64 .x19 = (tested t).readReg64 .x19 := by
    rw [tested_register, tested_register, left.values, right.values, same.values]
  have index : (tested s).readReg64 .x22 = (tested t).readReg64 .x22 := by
    rw [tested_register, tested_register, left.index, right.index]
  have sameValue := value_public valueS valueT (leftPC.trans rightPC.symm) testedSP array index (by
    simp only [scalarArea, valueArea, Crypto.HMACSHA256.regionSlice, valuesArea, same.values])
  have throughValueS := testS.append valueS.path
  have throughValueT := testT.append valueT.path
  obtain ⟨secondS, x, powerS⟩ := power_phase left more valueS (fun tag => throughValueS.keeps_code (left.loaded tag))
  obtain ⟨secondT, y, powerT⟩ := power_phase right continueT valueT (fun tag => throughValueT.keeps_code (right.loaded tag))
  have powerSP : a.sp = b.sp := valueS.stack.trans (testedSP.trans valueT.stack.symm)
  have factor : a.readReg64 .x21 = b.readReg64 .x21 := by
    have factS := valueS.registers.regs 21#5 (by decide +kernel)
    have factT := valueT.registers.regs 21#5 (by decide +kernel)
    rw [factS, factT, tested_register, tested_register, left.factor, right.factor]
    exact same.factor
  have samePower := power_public powerS powerT (valueS.site.trans valueT.site.symm) powerSP factor (left.stack.symm.trans (stack.trans right.stack))
  have afterPowerS := throughValueS.append powerS.path
  have afterPowerT := throughValueT.append powerT.path
  have latchS := latch_walk powerS.site (afterPowerS.keeps_code (left.loaded .shift)) powerS.live
  have latchT := latch_walk powerT.site (afterPowerT.keeps_code (right.loaded .shift)) powerT.live
  have sameLatch := latch_trace (powerS.site.trans powerT.site.symm) (powerS.stack.trans (powerSP.trans powerT.stack.symm))
  have pathS := afterPowerS.append latchS
  have pathT := afterPowerT.append latchT
  refine ⟨advanced x, advanced y, _, ?_, pathS, ?_,
    compose_iteration left more valueS powerS (fun tag => pathS.keeps_code (left.loaded tag)),
    compose_iteration right continueT valueT powerT (fun tag => pathT.keeps_code (right.loaded tag))⟩
  · simp only [List.length_append, valueS.cost, powerS.cost]
    rfl
  · rw [sameTest, sameValue, samePower, sameLatch]
    exact pathT

theorem loop_paired {base : Word} {c d : Invocation base} {s t : State} {i : Nat}
    (same : SamePublic c d) (left : LoopAt c s i) (right : LoopAt d t i) :
    ∃ u v trace, trace.length = 459 * (c.n - i) ∧
      LinkedExecution (imageAt base) s trace u ∧ LinkedExecution (imageAt base) t trace v ∧
      LoopAt c u c.n ∧ LoopAt d v d.n := by
  generalize hsteps : c.n - i = remaining
  induction remaining generalizing s t i with
  | zero =>
    have eq : i = c.n := by have := left.range; omega
    have rightExit : i = d.n := eq.trans same.n
    exact ⟨s, t, [], rfl, .nil _ left.live, .nil _ right.live, eq ▸ left, rightExit ▸ right⟩
  | succ remaining ih =>
    obtain ⟨a, b, first, firstSize, firstS, firstT, midS, midT⟩ :=
      iteration_paired same left right (by omega)
    obtain ⟨u, v, rest, restSize, restS, restT, doneS, doneT⟩ := ih midS midT (by omega)
    refine ⟨u, v, first ++ rest, ?_, firstS.append restS, firstT.append restT, doneS, doneT⟩
    rw [List.length_append, firstSize, restSize]
    omega

end Crypto.Kzg.ShiftVals.ARM64
