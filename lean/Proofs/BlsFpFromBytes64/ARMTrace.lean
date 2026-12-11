import Proofs.BlsFpFromBytes64.ARMTail
import Proofs.BlsFpFromBytes64.ARMInitTrace

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (call_state callerLeave addImm release_locals releaseLocals)
open Crypto.HMACSHA256.ARM64 (decodedEvents restore_code_events frameReturnEvents)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags call_observation_public)

private theorem args_no_flags (i : Stage) : needsFlags i.arguments = false := by cases i <;> decide +kernel

private theorem args_check (i : Stage) : checkPublic [19] i.arguments = true := by cases i <;> decide +kernel

private theorem stage_public (i : Stage) {base : Word} {s t : State}
    (a : s.pc = base + i.offset) (b : t.pc = base + i.offset)
    (sp : s.sp = t.sp) (saved : s.readReg64 .x19 = t.readReg64 .x19)
    {e f : List InstructionObservation} (runA : DispatchTrace base i s e) (runB : DispatchTrace base i t f) :
    e = f := by
  obtain ⟨_, argsA, rfl⟩ := runA
  obtain ⟨_, argsB, rfl⟩ := runB
  have same : PublicRegisters [19] s t := ⟨a.trans b.symm, sp, fun r member => by
    rcases List.mem_singleton.mp member with rfl
    exact saved⟩
  have sameArgs := public_sequence argsA argsB same (by rw [args_no_flags]; simp) (args_check i)
  have pcArgs := (call_cursor i a).trans (call_cursor i b).symm
  have spArgs := (prepare_arguments i base s a).stack.trans
    (sp.trans (prepare_arguments i base t b).stack.symm)
  have sameCall := call_observation_public (BitVec.ofInt 64 (i.delta - i.callOffset)) pcArgs spArgs
  rw [sameArgs, Stage.branch, sameCall]

private theorem child_public (i : Stage) {base : Word} {s t : State}
    (a : s.pc = base + i.offset) (b : t.pc = base + i.offset)
    (sp : s.sp = t.sp) (saved : s.readReg64 .x19 = t.readReg64 .x19) :
    PublicRegisters [0, 1, 2, 30] (entered i s) (entered i t) := by
  have argsA := prepare_arguments i base s a
  have argsB := prepare_arguments i base t b
  have entryA := entered_addresses i a
  have entryB := entered_addresses i b
  have values : i.values base s = i.values base t := by cases i <;> simp [Stage.values, sp, saved]
  refine ⟨entryA.1.trans entryB.1.symm, ?_, ?_⟩
  · simp only [entered, Stage.branch, call_state]
    exact argsA.stack.trans (sp.trans argsB.stack.symm)
  · intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · have h := argsA.output.trans ((congrArg Prod.fst values).trans argsB.output.symm)
      simpa [entered, Stage.branch, call_state, State.readReg64, State.writeReg64, State.setPC,
        RegFile.read, RegFile.write] using h
    · have h := argsA.first.trans ((congrArg (fun p => p.2.1) values).trans argsB.first.symm)
      simpa [entered, Stage.branch, call_state, State.readReg64, State.writeReg64, State.setPC,
        RegFile.read, RegFile.write] using h
    · have h := argsA.second.trans ((congrArg (fun p => p.2.2) values).trans argsB.second.symm)
      simpa [entered, Stage.branch, call_state, State.readReg64, State.writeReg64, State.setPC,
        RegFile.read, RegFile.write] using h
    · exact entryA.2.trans entryB.2.symm

private theorem mul_public (i : MulSite) {base : Word} {s t : State}
    (a : s.pc = base + i.stage.offset) (b : t.pc = base + i.stage.offset)
    (sp : s.sp = t.sp) (saved : s.readReg64 .x19 = t.readReg64 .x19)
    {e f : List InstructionObservation} (runA : MulTrace base i s e) (runB : MulTrace base i t f) :
    e = f := by
  obtain ⟨_, _, prepA, leafA, rfl⟩ := runA
  obtain ⟨_, _, prepB, leafB, rfl⟩ := runB
  have stage := stage_public i.stage a b sp saved prepA prepB
  have leaf := BlsFpMul.ARM64.StandardPublic.public_trace leafA leafB (child_public i.stage a b sp saved)
  rw [stage, leaf]

private theorem sum_public {base : Word} {s t : State}
    (a : s.pc = base + 152#64) (b : t.pc = base + 152#64)
    (sp : s.sp = t.sp) (saved : s.readReg64 .x19 = t.readReg64 .x19)
    {e f : List InstructionObservation} (runA : SumTrace base s e) (runB : SumTrace base t f) :
    e = f := by
  obtain ⟨_, _, prepA, leafA, rfl⟩ := runA
  obtain ⟨_, _, prepB, leafB, rfl⟩ := runB
  have stage := stage_public .sum a b sp saved prepA prepB
  have leaf := BlsFpAdd.ARM64.Standard.public_trace leafA leafB (child_public .sum a b sp saved)
  rw [stage, leaf]

private theorem stack_public {s t sa sb : State} (same : SamePublic s t) (a : Pointers s sa)
    (b : Pointers t sb) : sa.sp = sb.sp :=
  a.localStack.trans ((by rw [low_address, low_address, same.stack] :
    (low s).base = (low t).base).trans b.localStack.symm)

private theorem saved_public {s t sa sb : State} (same : SamePublic s t) (a : Pointers s sa)
    (b : Pointers t sb) : sa.readReg64 .x19 = sb.readReg64 .x19 :=
  a.result.trans (same.destination.trans b.result.symm)

theorem body_public {base : Word} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {e f : List InstructionObservation} (runA : BodyTrace base a.cpu e) (runB : BodyTrace base b.cpu f) :
    e = f := by
  obtain ⟨_, _, _, _, initA, lowA, highA, sumA, ptrFirstA, ptrSecondA, firstPcA, secondPcA, rfl⟩ := runA
  obtain ⟨_, _, _, _, initB, lowB, highB, sumB, ptrFirstB, ptrSecondB, firstPcB, secondPcB, rfl⟩ := runB
  have readyA := initialized_facts a
  have readyB := initialized_facts b
  have pcA : (initialized a.cpu).pc = base + MulSite.low.stage.offset := by
    change _ = base + 116#64
    rw [readyA.pc, a.pc]
  have pcB : (initialized b.cpu).pc = base + MulSite.low.stage.offset := by
    change _ = base + 116#64
    rw [readyB.pc, b.pc]
  rw [init_public a b same initA initB, mul_public .low pcA pcB
      (stack_public same readyA.pointers readyB.pointers) (saved_public same readyA.pointers readyB.pointers) lowA lowB,
    mul_public .high firstPcA firstPcB (stack_public same ptrFirstA ptrFirstB)
      (saved_public same ptrFirstA ptrFirstB) highA highB,
    sum_public secondPcA secondPcB (stack_public same ptrSecondA ptrSecondB)
      (saved_public same ptrSecondA ptrSecondB) sumA sumB]

private theorem release_observation (s : State) :
    instructionObservation (addImm .sp .sp 144) s =
      ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 144#64, []⟩ := by
  simp [instructionObservation, dataAccesses, addImm, execInstWithSvc, execAddSubImm,
    evalAddSub, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    addWithCarry64_add, State.advancePC]

private theorem tail_events {base : Word} (c : Invocation base) :
    decodedEvents leave (afterSum c.cpu) =
      ⟨base + 168#64, base + 172#64, c.cpu.sp - 240#64, c.cpu.sp - 96#64, []⟩ ::
      frameReturnEvents (base + 172#64) (c.cpu.sp - 96#64) 96#64 (c.cpu.readReg64 .lr) := by
  obtain ⟨_, _, facts, _⟩ := body_run c
  have final := finish c facts
  rw [leave, callerLeave, decodedEvents, release_observation]
  change _ :: decodedEvents _ (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 144) (afterSum c.cpu)) = _
  rw [release_locals,
    restore_code_events _ _ final.frameAligned final.frameRead, final.frameLink, final.frameSP,
    facts.pc, facts.stack, low_address, saved_address]
  simp [releaseLocals, State.writeReg64, State.advancePC, facts.pc, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceAdd]

theorem public_trace {base : Word} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {e f : List InstructionObservation} (runA : Transcript base a.cpu e) (runB : Transcript base b.cpu f) :
    e = f := by
  obtain ⟨_, _, bodyA, endA, rfl⟩ := runA
  obtain ⟨_, _, bodyB, endB, rfl⟩ := runB
  rw [body_public a b same bodyA bodyB, events_of_replay endA, events_of_replay endB,
    tail_events a, tail_events b, same.stack, same.link]

end Crypto.BlsFpFromBytes64.ARM64
