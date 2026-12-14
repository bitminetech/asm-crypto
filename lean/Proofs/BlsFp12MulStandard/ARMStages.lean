import Proofs.BlsFp12MulStandard.ARMChild

namespace Crypto.BlsFp12MulStandard.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.AES128CTR.ARM64 (call_observation_public)

private theorem argument_events (site : Site) {s t : State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (arguments site) s = decodedEvents (arguments site) t := by
  rcases site with ⟨out, op⟩
  cases op <;>
    simp (config := {decide := true}) [arguments, Site.arguments, Operation.first, Operation.second, decodedEvents,
      instructionObservation, dataAccesses, addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, State.readReg, State.writeReg, State.writeReg64, State.advancePC,
      pc, sp, BitVec.add_assoc]

theorem Dispatch.public_trace {base : Address} {origin origin' s t : State} {site : Site} {offset}
    {events events' : List InstructionObservation}
    (a : Dispatch base origin s site offset events) (b : Dispatch base origin' t site offset events')
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) : events = events' := by
  have sl := arguments_effect site s
  have tl := arguments_effect site t
  rw [a.observations, b.observations, argument_events site pc sp]
  unfold call
  rw [call_observation_public _ (sl.pc.trans (by rw [pc, ← tl.pc]))
    (sl.stack.trans (sp.trans tl.stack.symm))]

theorem Dispatch.event_count {base : Address} {origin s : State} {site : Site} {offset events}
    (path : Dispatch base origin s site offset events) : events.length = (arguments site).length + 1 := by
  rw [path.observations, List.length_append, List.length_singleton, decodedEvents_length]

structure Cursor (base : Address) (origin now : State) (offset : Nat) : Prop where
  pc : now.pc = base + BitVec.ofNat 64 offset
  live : now.status = .Running
  pointers : Pointers origin now
  context : Context base origin now

def stageBudget (sites : List (Site × Nat)) : Nat :=
  (sites.map (fun stage => (arguments stage.1).length + 1 + childBound stage.1.operation)).sum

structure StagesResult (base : Address) (origin first last : State)
    (sites : List (Site × Nat)) (events : List InstructionObservation) : Prop where
  path : LinkedExecution (imageAt base) first events last
  flow : Flow (layout origin) (sites.map Prod.fst) first.mem last.mem
  cursor : Cursor base origin last 184
  platform : last.readReg64 .x18 = first.readReg64 .x18 ∧
    last.vregs = first.vregs ∧ last.fpsr = first.fpsr ∧ last.tpidrEl0 = first.tpidrEl0
  outside : ∀ p, ¬(layout origin).child.Contains p → ¬((layout origin).region .scratch).Contains p →
      ¬((layout origin).region .sums).Contains p →
    ¬((layout origin).region .result).Contains p → last.mem.cells p = first.mem.cells p

private theorem entry_context {base : Address} {origin s : State} {site offset events}
    (ctx : Context base origin s) (front : Dispatch base origin s site offset events) :
    Context base origin (entered site offset s) :=
  ctx.advance front.walk (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) front.memory)

private theorem prefix_platform (site : Site) (offset : Nat) (s : State) :
    (entered site offset s).readReg64 .x18 = s.readReg64 .x18 ∧
      (entered site offset s).vregs = s.vregs ∧ (entered site offset s).fpsr = s.fpsr ∧
      (entered site offset s).tpidrEl0 = s.tpidrEl0 := by
  have safe : (arguments site).all
      (Crypto.AES128CTR.ARM64.preservesRegisters (fun n : Nat => n == 18)) = true := by
    rcases site with ⟨out, op⟩
    cases op <;> rfl
  have stable := Crypto.AES128CTR.ARM64.decoded_register_frame _ (arguments site) s safe
  unfold entered call
  rw [Crypto.Poly1305.ARM64.call_state]
  refine ⟨?_, stable.vectors, stable.fpsr, stable.threadPointer⟩
  have reg := stable.regs 18#5 (by decide)
  simpa [State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write] using reg

private theorem stage_platform {base : Address} {origin s out : State} {site offset frontEvents childEvents}
    (front : Dispatch base origin s site offset frontEvents)
    (child : ChildResult base origin (entered site offset s) out site childEvents) :
    out.readReg64 .x18 = s.readReg64 .x18 ∧ out.vregs = s.vregs ∧ out.fpsr = s.fpsr ∧ out.tpidrEl0 = s.tpidrEl0 := by
  have pre := prefix_platform site offset s
  exact ⟨(child.registers.regs 18#5 (by decide)).trans pre.1,
    child.registers.vectors.trans pre.2.1, child.registers.fpsr.trans pre.2.2.1,
    child.registers.threadPointer.trans pre.2.2.2⟩

set_option maxHeartbeats 10000000 in
theorem stages_pair {base : Address} (c d : Invocation base) (sameLayout : layout c.cpu = layout d.cpu)
    (sites : List (Site × Nat)) (start : Nat) {s t : State} (written : List Destination)
    (left : Cursor base c.cpu s start) (right : Cursor base d.cpu t start)
    (canL : CanonicalMemory (layout c.cpu) s.mem written)
    (canR : CanonicalMemory (layout d.cpu) t.mem written)
    (checked : checkStages start sites = true)
    (init : initialized written (sites.map Prod.fst) = true)
    (legal : sites.all (fun stage => supported stage.1) = true) :
    ∃ outL outR events, events.length ≤ stageBudget sites ∧
      StagesResult base c.cpu s outL sites events ∧ StagesResult base d.cpu t outR sites events := by
  induction sites generalizing start s t written with
  | nil =>
    have stop : start = 184 := beq_iff_eq.mp checked
    subst start
    exact ⟨s, t, [], Nat.zero_le _, ⟨.nil _ left.live, .nil _, left, ⟨rfl,rfl,rfl,rfl⟩, fun _ _ _ _ _ => rfl⟩,
      ⟨.nil _ right.live, .nil _, right, ⟨rfl,rfl,rfl,rfl⟩, fun _ _ _ _ _ => rfl⟩⟩
  | cons pair rest ih =>
    rcases pair with ⟨site, offset⟩
    have afterCheck := checked
    simp only [checkStages, Bool.and_eq_true] at afterCheck
    simp only [List.map_cons, initialized, Bool.and_eq_true] at init
    simp only [List.all_cons, Bool.and_eq_true] at legal
    obtain ⟨e, enterL⟩ := dispatch left.pointers left.pc left.live c.alignedPC (left.context.loaded .wrapper) checked
    obtain ⟨f, enterR⟩ := dispatch right.pointers right.pc right.live d.alignedPC (right.context.loaded .wrapper) checked
    have sameSP : s.sp = t.sp := by
      rw [left.pointers.work, right.pointers.work]
      exact congrArg (fun l : Layout => l.base .scratch) sameLayout
    have headEq := enterL.public_trace enterR (left.pc.trans right.pc.symm) sameSP
    have ctxL := entry_context left.context enterL
    have ctxR := entry_context right.context enterR
    have inputL : Ready (layout c.cpu) (entered site offset s).mem site.operation :=
      enterL.memory.symm ▸ Ready.of_initialized canL init.1.1.1 init.1.1.2
    have inputR : Ready (layout d.cpu) (entered site offset t).mem site.operation :=
      enterR.memory.symm ▸ Ready.of_initialized canR init.1.1.1 init.1.1.2
    have calledSP : (entered site offset s).sp = (entered site offset t).sp := by
      rw [enterL.args.pointers.work, enterR.args.pointers.work]
      exact congrArg (fun l : Layout => l.base .scratch) sameLayout
    obtain ⟨u, v, nested, bound, stepL, stepR⟩ :=
      child_pair c d site enterL.args enterR.args ctxL ctxR inputL inputR sameLayout calledSP legal.1
    have flowL : Step (layout c.cpu) site s.mem u.mem := enterL.memory ▸ stepL.step
    have flowR : Step (layout d.cpu) site t.mem v.mem := enterR.memory ▸ stepR.step
    have nextL : Cursor base c.cpu u (offset + 4) :=
      ⟨stepL.returnPC.trans enterL.args.link, stepL.live, stepL.pointers enterL.args.pointers,
        ctxL.after_child c stepL⟩
    have nextR : Cursor base d.cpu v (offset + 4) :=
      ⟨stepR.returnPC.trans enterR.args.link, stepR.live, stepR.pointers enterR.args.pointers,
        ctxR.after_child d stepR⟩
    obtain ⟨x, y, suffix, size, restL, restR⟩ :=
      ih (offset + 4) (site.writes written) nextL nextR
        (canL.advance (valid_layout c) flowL) (canR.advance (valid_layout d) flowR)
        afterCheck.2 init.2 legal.2
    have earlyL := stage_platform enterL stepL
    have earlyR := stage_platform enterR stepR
    have step_outside (other : Invocation base) {orig after : State} {path}
        (step : ChildResult base other.cpu orig after site path)
        (p : Address) (noChild : ¬(layout other.cpu).child.Contains p)
        (noWork : ¬((layout other.cpu).region .scratch).Contains p)
        (noSums : ¬((layout other.cpu).region .sums).Contains p)
        (noResult : ¬((layout other.cpu).region .result).Contains p) : after.mem.cells p = orig.mem.cells p := by
      apply step.step.outside p noChild
      intro hit
      have part := field_inside (valid_layout other) site.destination.group site.destination.index p hit
      cases dest : site.destination with
      | scratch i => exact noWork (by simpa only [dest, Destination.group] using part)
      | sums i => exact noSums (by simpa only [dest, Destination.group] using part)
      | result i => exact noResult (by simpa only [dest, Destination.group] using part)

    refine ⟨x, y, e ++ (nested ++ suffix), ?_, ?_, ?_⟩
    · have eSize := enterL.event_count
      simp only [stageBudget, List.map_cons, List.sum_cons, List.length_append] at size ⊢
      omega
    · exact ⟨enterL.walk.append (stepL.path.append restL.path), .step flowL restL.flow, restL.cursor,
        ⟨restL.platform.1.trans earlyL.1, restL.platform.2.1.trans earlyL.2.1,
          restL.platform.2.2.1.trans earlyL.2.2.1, restL.platform.2.2.2.trans earlyL.2.2.2⟩,
        fun p nc nw ns nr => (restL.outside p nc nw ns nr).trans ((step_outside c stepL p nc nw ns nr).trans
          (congrArg (fun m : Arm64.Memory => m.cells p) enterL.memory))⟩
    · rw [headEq]
      exact ⟨enterR.walk.append (stepR.path.append restR.path), .step flowR restR.flow, restR.cursor,
        ⟨restR.platform.1.trans earlyR.1, restR.platform.2.1.trans earlyR.2.1,
          restR.platform.2.2.1.trans earlyR.2.2.1, restR.platform.2.2.2.trans earlyR.2.2.2⟩,
        fun p nc nw ns nr => (restR.outside p nc nw ns nr).trans ((step_outside d stepR p nc nw ns nr).trans
          (congrArg (fun m : Arm64.Memory => m.cells p) enterR.memory))⟩

end Crypto.BlsFp12MulStandard.ARM64
