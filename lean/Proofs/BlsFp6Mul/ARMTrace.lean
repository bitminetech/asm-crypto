import Proofs.BlsFp6Mul.ARMSerial
import Proofs.BlsFp2Mul.ARMTraceExact
import Proofs.BlsG1Neg.ARM64CopyTrace
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFp6Mul.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay call_state addImm reserveLocals callerEnter)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.Kzg.FrSub.ARM64 (publicArgsFor trace_of_public_for)
open Crypto.HMACSHA256.ARM64
  (decodedEvents decodedEvents_append save_code_events enter_code enteredState frameEnterEvents)
open Crypto.BlsFp12Conjugate.ARM64 (move)

structure SamePublic (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  result : s.readReg64 .x0 = t.readReg64 .x0
  left : s.readReg64 .x1 = t.readReg64 .x1
  right : s.readReg64 .x2 = t.readReg64 .x2
  lr : s.readReg64 .lr = t.readReg64 .lr

theorem SamePublic.layout {s t : Arm64.State} (same : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsFp6Mul.ARM64.layout
  rw [same.result, same.left, same.right, same.sp, show stack s = stack t by unfold stack; rw [same.sp]]

theorem observed {image : Arm64.Program} {code : List Arm64.Instr} {s out : Arm64.State}
    {seen : List InstructionObservation} (run : Replay image s code seen out) : seen = decodedEvents code s := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => rw [decodedEvents, ih]; rfl

def quiet (pc sp : Word) : InstructionObservation := ⟨pc, pc + 4#64, sp, sp, []⟩

private theorem moves_events (s : Arm64.State) :
    decodedEvents [move .x19 .x0, move .x20 .x1, move .x21 .x2] s =
      [quiet s.pc s.sp, quiet (s.pc + 4#64) s.sp, quiet (s.pc + 8#64) s.sp] := by
  simp (config := {decide := true}) [quiet, decodedEvents, instructionObservation, dataAccesses,
    move, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

private theorem reserve_observation (s : Arm64.State) :
    instructionObservation (Crypto.Poly1305.ARM64.subImm .sp .sp 768) s =
      ⟨s.pc, s.pc+4#64, s.sp, s.sp-768#64, []⟩ := by
  simp [instructionObservation, dataAccesses, Crypto.Poly1305.ARM64.subImm, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
  exact addWithCarry64_sub s.sp 768#64

theorem capture_events {base : Word} (c : Invocation base) :
    decodedEvents capture c.cpu = frameEnterEvents base c.cpu.sp 96#64 ++
      [⟨base + 28#64, base + 32#64, c.cpu.sp - 96#64, (layout c.cpu).work, []⟩,
       quiet (base + 32#64) (layout c.cpu).work, quiet (base + 36#64) (layout c.cpu).work,
       quiet (base + 40#64) (layout c.cpu).work] := by
  rw [capture, callerEnter, List.append_assoc, decodedEvents_append,
    save_code_events _ _ c.stackAligned c.saveAligned (frame_write c),
    enter_code _ _ c.stackAligned c.saveAligned (frame_write c)]
  let q := enteredState c.cpu 96#64
  change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++
    (instructionObservation (Crypto.Poly1305.ARM64.subImm .sp .sp 768) q ::
      decodedEvents [move .x19 .x0, move .x20 .x1, move .x21 .x2]
        (Crypto.ChaCha20.ARM64.execute (Crypto.Poly1305.ARM64.subImm .sp .sp 768) q)) = _
  rw [reserve_observation, Crypto.Poly1305.ARM64.reserve_locals, moves_events]
  have pc : q.pc = base + 28#64 := congrArg (· + 28#64) c.pc
  have sp : q.sp = c.cpu.sp - 96#64 := rfl
  have allocated : (reserveLocals q 768).sp = (layout c.cpu).work := by
    change c.cpu.sp - 96#64 - 768#64 = c.cpu.sp - 864#64
    bv_omega
  have setup : (reserveLocals q 768).pc = base + 32#64 := by
    change q.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have work : q.sp - 768#64 = (layout c.cpu).work := allocated
  rw [c.pc, work, pc, sp, setup, allocated]
  simp only [BitVec.add_assoc, show 28#64 + 4#64 = 32#64 from rfl,
    show 32#64 + 4#64 = 36#64 from rfl, show 32#64 + 8#64 = 40#64 from rfl]

private theorem argue_public (site : Site) {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (arguments site) s = decodedEvents (arguments site) t := by
  rcases site with ⟨i, op⟩
  cases op <;>
    simp (config := {decide := true}) [arguments, Operation.inputs, decodedEvents,
      instructionObservation, dataAccesses, addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, pc, sp, BitVec.add_assoc]

private theorem shared_binary {s t : Arm64.State} (same : SamePublic s t) :
    PublicRegisters (publicArgsFor 16 false) s t := by
  refine ⟨same.pc, same.sp, ?_⟩
  intro r h
  change r ∈ ([0,1,2,30] : List (BitVec 5)) at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact same.result
  · exact same.left
  · exact same.right
  · exact same.lr

private theorem shared_mul {s t : Arm64.State} (same : SamePublic s t) :
    PublicRegisters BlsFp2Mul.ARM64.publicEntry s t := by
  exact shared_binary same

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem child_public {base : Word} {op : Operation} {s t outS outT : Arm64.State}
    {a b : List InstructionObservation} (same : SamePublic s t)
    (one : ChildTrace base s outS op a) (two : ChildTrace base t outT op b) : a = b := by
  cases one with
  | multiply walk => cases two with
    | multiply other => exact BlsFp2Mul.ARM64.public_trace walk other (shared_mul same)
  | add walk => cases two with
    | add other => exact trace_of_public_for walk other (shared_binary same) (by decide +kernel)
  | subtract walk => cases two with
    | subtract other => exact trace_of_public_for walk other (shared_binary same) (by decide +kernel)
  | nonresidue h walk => cases two with
    | nonresidue k other =>
      exact BlsFp2MulNr.ARM64.public_trace ⟨same.pc, same.sp, same.left, same.result, same.lr⟩
        h.boundary k.boundary h.copy k.copy h.returning k.returning h.aligned k.aligned
        (beq_iff_eq.mp h.returning.align) (beq_iff_eq.mp k.returning.align) h.write k.write walk other

private theorem nr_count {base : Word} {s : Arm64.State} {trace : BlsFp2MulNr.ARM64.Trace}
    (route : BlsFp2MulNr.ARM64.Route base s trace) : (trace.events s).length = 101 := by
  simp only [BlsFp2MulNr.ARM64.Trace.events, List.length_append, List.length_singleton,
    route.start.event_count, route.subPath.event_count, route.args.event_count,
    route.addPath.event_count, route.finish.event_count]
  decide +kernel

def childCount : Operation → Nat
  | .multiply .. => BlsFp2Mul.ARM64.code.length
  | .add .. => BlsFp2Add.ARM64.code.length
  | .subtract .. => BlsFp2Sub.ARM64.code.length
  | .nonresidue .. => 101

theorem child_count {base : Word} {op : Operation} {s out : Arm64.State}
    {events : List InstructionObservation} (walk : ChildTrace base s out op events) :
    events.length = childCount op := by
  cases walk with
  | multiply walk | add walk | subtract walk => exact walk.event_count
  | nonresidue _ walk => exact nr_count walk

private theorem same_dispatch {base : Word} {s t curr next : Arm64.State} {site : Site} {offset : Nat}
    {a b : List InstructionObservation} (same : SamePublic s t) (pc : curr.pc = next.pc)
    (pa : Pointers s curr) (pb : Pointers t next)
    (one : Dispatch base s curr site offset a) (two : Dispatch base t next site offset b) :
    a = b := by
  obtain ⟨x, oneArgs, rfl⟩ := one.trace
  obtain ⟨y, twoArgs, rfl⟩ := two.trace
  have sp : curr.sp = next.sp := by rw [pa.work, pb.work, same.layout]
  have ea := arguments_effect site curr
  have eb := arguments_effect site next
  have events := argue_public site pc sp
  apply congrArg₂ List.append
  · rw [observed oneArgs, observed twoArgs]
    exact events
  · apply congrArg (fun e => [e])
    exact call_observation_public _ (ea.pc.trans (by rw [pc, ← eb.pc]))
      (ea.stack.trans (sp.trans eb.stack.symm))

private theorem same_entry {base : Word} {s t curr next : Arm64.State} {site : Site} {offset : Nat}
    {a b : List InstructionObservation} (same : SamePublic s t)
    (one : Dispatch base s curr site offset a) (two : Dispatch base t next site offset b)
    (binary : Operation.secondArg site.operation ≠ none) :
    SamePublic (entered site offset curr) (entered site offset next) := by
  refine ⟨one.located.pc.trans two.located.pc.symm, ?_, ?_, ?_, ?_, one.link.trans two.link.symm⟩
  · rw [one.located.stack, two.located.stack, same.layout]
  · rw [one.located.output, two.located.output, same.layout]
  · rw [one.located.first, two.located.first, same.layout]
  · cases h : Operation.secondArg site.operation with
    | none => exact False.elim (binary h)
    | some operand => rw [one.located.second operand h, two.located.second operand h, same.layout]

private theorem one_child_public {base : Word} {s t curr next u v : Arm64.State}
    {site : Site} {offset : Nat} {a b x y : List InstructionObservation}
    (same : SamePublic s t) (one : Dispatch base s curr site offset a)
    (two : Dispatch base t next site offset b) (first : ChildTrace base (entered site offset curr) u site.operation x)
    (second : ChildTrace base (entered site offset next) v site.operation y) : x = y := by
  rcases site with ⟨i, op⟩
  cases op with
  | multiply a b => exact child_public (same_entry same one two (by intro none; cases none)) first second
  | add a b => exact child_public (same_entry same one two (by intro none; cases none)) first second
  | subtract a b => exact child_public (same_entry same one two (by intro none; cases none)) first second
  | nonresidue a =>
    cases first with
    | nonresidue h walk =>
      cases second with
      | nonresidue k other =>
        have nr : BlsFp2MulNr.ARM64.SamePublic _ _ :=
          ⟨one.located.pc.trans two.located.pc.symm, by rw [one.located.stack, two.located.stack, same.layout],
            by rw [BlsFp2MulNr.ARM64.input, BlsFp2MulNr.ARM64.input, one.located.first, two.located.first, same.layout],
            by rw [BlsFp2MulNr.ARM64.output, BlsFp2MulNr.ARM64.output, one.located.output, two.located.output, same.layout],
            one.link.trans two.link.symm⟩
        exact BlsFp2MulNr.ARM64.public_trace nr
          h.boundary k.boundary h.copy k.copy h.returning k.returning h.aligned k.aligned
          (beq_iff_eq.mp h.returning.align) (beq_iff_eq.mp k.returning.align) h.write k.write walk other

theorem stages_public {base : Word} {s t curr next : Arm64.State} {sites : List (Site × Nat)}
    {x y : List InstructionObservation} (same : SamePublic s t)
    (one : StagesTrace base s curr sites x) (two : StagesTrace base t next sites y) : x = y := by
  induction one generalizing next y with
  | nil => cases two; rfl
  | @cons curr child site offset rest arg childEvents more pointers i pc cert call path tail ih =>
    cases two with
    | cons ptr j pc' cert' call' path' tail' =>
      have eq : i = j := by
        simp only [checkStages, Bool.and_eq_true, beq_iff_eq] at cert cert'
        exact cert.1.1.1.trans cert'.1.1.1.symm
      have sharedPC := pc.trans (eq.symm ▸ pc'.symm)
      rw [same_dispatch same sharedPC pointers ptr call call',
        one_child_public same call call' path path', ih tail']

def stagesCount (sites : List (Site × Nat)) : Nat :=
  (sites.map (fun (site, _) => (arguments site).length + 1 + childCount site.operation)).sum

theorem stages_count {base : Word} {initial s : Arm64.State} {sites : List (Site × Nat)}
    {events : List InstructionObservation} (trace : StagesTrace base initial s sites events) :
    events.length = stagesCount sites := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ call child _ ih =>
    obtain ⟨args, path, rfl⟩ := call.trace
    simp only [List.length_append, List.length_singleton, path.event_count, child_count child, ih,
      stagesCount, List.map_cons, List.sum_cons, Nat.add_assoc]

end Crypto.BlsFp6Mul.ARM64
