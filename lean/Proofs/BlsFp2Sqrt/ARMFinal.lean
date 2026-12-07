import Proofs.BlsFp2Sqrt.ARMSuccess

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsG1Add.ARM64 (boolWord)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameReturnEvents)

structure SamePublic {base : Address} (c d : Invocation base) : Prop where
  layout : SameLayout c.cpu d.cpu
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr
  accepted : Crypto.BlsFp2Sqrt.ARM64.accepted c.cpu = Crypto.BlsFp2Sqrt.ARM64.accepted d.cpu

structure OutputResult {base : Address} (c : Invocation base) (before out : State) : Prop where
  value : ∀ value, reference (inputValue c.cpu) = some value →
    (readFp2 out.mem (outputArea c.cpu).base).values = value
  failure : reference (inputValue c.cpu) = none → out.mem = before.mem
  frame : ∀ p, ¬(outputArea c.cpu).Contains p → out.mem.cells p = before.mem.cells p
  returned : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  code : out.readReg64 .x0 = if accepted c.cpu then 0#64 else 10#64

private theorem accept_head_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents acceptHead (s.setPC (s.pc + 4#64)) =
      decodedEvents acceptHead (t.setPC (t.pc + 4#64)) := by
  simp (config := {decide := true}) [acceptHead, compareZero, Crypto.Poly1305.ARM64.addImm,
    Crypto.BlsFp12Conjugate.ARM64.move, initializeCounter, decodedEvents, instructionObservation,
    dataAccesses, execInstWithSvc, execAddSubImm, evalAddSub, execLogicalShift, evalLogical,
    execMoveWide, addWithCarry64_add, checkRegSPAligned, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.setPState, State.setPC, State.advancePC,
    RegFile.read, RegFile.write, pc, sp, BitVec.add_assoc]

private theorem finish_trace {base : Address} {c d : Invocation base} {s t : State}
    (same : SamePublic c d) (left : Returned c.cpu s) (right : Returned d.cpu t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents leave s = decodedEvents leave t := by
  rw [left.observations, right.observations, same.link, pc, sp]

theorem finish_pair {base : Address} (c d : Invocation base) {s t : State}
    (left : Candidates c s) (right : Candidates d t) (same : SamePublic c d) :
    ∃ s' t' events, events.length ≤ 80 ∧ LinkedExecution (imageAt base) s events s' ∧
      LinkedExecution (imageAt base) t events t' ∧ OutputResult c s s' ∧ OutputResult d t t' ∧
      (∃ endingS endingT, s' = completed endingS ∧ t' = completed endingT ∧
        Returned c.cpu endingS ∧ Returned d.cpu endingT) := by
  have pc := left.next.pc.trans right.next.pc.symm
  have sp : s.sp = t.sp := by
    rw [left.next.pointers.work, right.next.pointers.work, work_base, work_base, same.layout.stack]
  have work (s t : State) (same : s.sp = t.sp) : (workArea s).base = (workArea t).base := by
    rw [work_base, work_base, same]
  have beforeSP := work c.cpu d.cpu same.layout.stack
  cases accept : accepted c.cpu with
  | false =>
    have rejectT := same.accepted.symm.trans accept
    have ls : s.readReg64 .x21 = 0#64 := by rw [left.success, ← accepted_eq, accept]; rfl
    have rs : t.readReg64 .x21 = 0#64 := by rw [right.success, ← accepted_eq, rejectT]; rfl
    obtain ⟨a, pathA, eventA⟩ := reject_path left.next.pc left.next.live ls (left.next.context.loaded .wrapper)
    obtain ⟨b, pathB, eventB⟩ := reject_path right.next.pc right.next.live rs (right.next.context.loaded .wrapper)
    have one : a = b := by rw [eventA, eventB, pc, sp]
    have spS : (rejected s).sp = (workArea c.cpu).base := left.next.pointers.work
    have spT : (rejected t).sp = (workArea d.cpu).base := right.next.pointers.work
    have backPC {x : State} (pc : x.pc = base + 396#64) : (rejected x).pc = base+468#64 := by
      change x.pc + 72#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    have ctx (k : Invocation base) {x : State} {ev : List InstructionObservation} (o : Candidates k x)
        (path : LinkedExecution (imageAt base) x ev (rejected x)) : ReturnContext base k.cpu (rejected x) :=
      ⟨path.keeps_code (o.next.context.loaded .wrapper), o.next.context.read, o.next.context.saved⟩
    obtain ⟨endA, tailA, retA, obsA⟩ := return_run c (backPC left.next.pc) spS left.next.live (ctx c left pathA)
    obtain ⟨endB, tailB, retB, obsB⟩ := return_run d (backPC right.next.pc) spT right.next.live (ctx d right pathB)
    have two : endA = endB := obsA.trans ((finish_trace same retA retB
      ((backPC left.next.pc).trans (backPC right.next.pc).symm) (spS.trans (beforeSP.trans spT.symm))).trans obsB.symm)
    have results (k : Invocation base) (x : State) (done : Returned k.cpu (rejected x))
        (bad : accepted k.cpu = false) : OutputResult k x (completed (rejected x)) := by
      have mem : (completed (rejected x)).mem = x.mem := done.memory
      refine ⟨?_, fun _ => mem, fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mem,
        done.pc, done.sp, done.live, ?_⟩
      · intro n h
        simp [accepted, h] at bad
      · rw [done.status, bad]
        rfl
    have budget : (a ++ endA).length ≤ 80 := by
      rw [eventA, obsA, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
      simp only [List.length_cons, List.length_nil]
      decide +kernel
    exact ⟨_, _, _, budget, pathA.append tailA, one.symm ▸ two.symm ▸ pathB.append tailB,
      results c s retA accept, results d t retB rejectT, ⟨_, _, rfl, rfl, retA, retB⟩⟩
  | true =>
    have acceptT := same.accepted.symm.trans accept
    obtain ⟨a, pathA, outS, eventA⟩ := success_exit c left accept
    obtain ⟨b, pathB, outT, eventB⟩ := success_exit d right acceptT
    have slotEq := same_arg same.layout base (.work 2)
    change (slot c.cpu 2).base = (slot d.cpu 2).base at slotEq
    have one : a = b := by rw [eventA, eventB, accept_head_public s t pc sp, pc, sp, slotEq, same.layout.output]
    obtain ⟨endA, tailA, retA, obsA⟩ := return_run c outS.pc outS.stack outS.live outS.ready
    obtain ⟨endB, tailB, retB, obsB⟩ := return_run d outT.pc outT.stack outT.live outT.ready
    have two : endA = endB := obsA.trans ((finish_trace same retA retB (outS.pc.trans outT.pc.symm)
      (outS.stack.trans (beforeSP.trans outT.stack.symm))).trans obsB.symm)
    have results (k : Invocation base) (x : State) (finish : SuccessExit k x)
        (done : Returned k.cpu (acceptedExit x)) (yes : accepted k.cpu = true) :
        OutputResult k x (completed (acceptedExit x)) := by
      refine ⟨?_, ?_, ?_, done.pc, done.sp, done.live, ?_⟩
      · intro desired exactValue
        rw [done.memory, finish.value]
        exact Option.some.inj ((accepted_pair_value k.cpu yes).symm.trans exactValue)
      · intro none
        simp [accepted, none] at yes
      · intro p off
        rw [done.memory]
        exact finish.frame p off
      · rw [done.status, finish.status, yes]
        rfl
    have outputN (p q u v : Address) : (outputSchedule p q u v 6).length = 60 := rfl
    have budget : (a ++ endA).length ≤ 80 := by
      rw [eventA, obsA]
      simp only [outputN, List.length_append, List.length_cons, List.length_nil,
        Crypto.HMACSHA256.ARM64.decodedEvents_length]
      decide +kernel
    exact ⟨_, _, _, budget, pathA.append tailA, one.symm ▸ two.symm ▸ pathB.append tailB,
      results c s outS retA accept, results d t outT retB acceptT, ⟨_, _, rfl, rfl, retA, retB⟩⟩

end Crypto.BlsFp2Sqrt.ARM64
