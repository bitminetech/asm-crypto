import Proofs.BlsG2Affine.ARMChild
import Proofs.BlsG2Affine.ARMCopy

namespace Crypto.BlsG2Affine.ARM64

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
    simp (config := {decide := true}) [arguments, Site.nativeArguments, decodedEvents,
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
  (sites.map (fun stage => (arguments stage.1).length + 1 + childBound stage.1.operation + (afterCall stage.1).length)).sum

structure StagesResult (base : Address) (origin first last : State)
    (sites : List (Site × Nat)) (events : List InstructionObservation) : Prop where
  path : LinkedExecution (imageAt base) first events last
  flow : Flow (read (layout origin)) (sites.map Prod.fst) first.mem last.mem
  cursor : Cursor base origin last 224
  platform : last.readReg64 .x18 = first.readReg64 .x18 ∧
    last.vregs = first.vregs ∧ last.fpsr = first.fpsr ∧ last.tpidrEl0 = first.tpidrEl0
  outside : ∀ p, ¬(layout origin).child.Contains p → ¬((layout origin).region .temporary).Contains p →
    ¬(outputArea origin).Contains p → last.mem.cells p = first.mem.cells p

private theorem entry_context {base : Address} {origin s : State} {site offset events}
    (ctx : Context base origin s) (front : Dispatch base origin s site offset events) :
    Context base origin (entered site offset s) :=
  ctx.advance front.walk (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) front.memory)

private theorem advance_context {base : Address} (c : Invocation base) {s out : State} {site events}
    (ctx : Context base c.cpu s) (child : ChildResult base c.cpu s out site events)
    (writable : site.output.buffer ≠ .input) :
    Context base c.cpu out := by
  apply ctx.advance child.path
  intro p hold
  apply child.outside p
  · intro changeStack
    exact c.noConstantWrite p (.inr (child_inside c p changeStack)) hold
  · intro changeOutput
    exact c.noConstantWrite p (writable_op c site.output writable p changeOutput) hold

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
    (child : ChildResult base origin (entered site offset s) out {site with output := site.destination} childEvents) :
    out.readReg64 .x18 = s.readReg64 .x18 ∧ out.vregs = s.vregs ∧ out.fpsr = s.fpsr ∧ out.tpidrEl0 = s.tpidrEl0 := by
  have pre := prefix_platform site offset s
  exact ⟨(child.registers.regs 18#5 (by decide)).trans pre.1,
    child.registers.vectors.trans pre.2.1, child.registers.fpsr.trans pre.2.2.1,
    child.registers.threadPointer.trans pre.2.2.2⟩

set_option maxHeartbeats 10000000 in
theorem stages_pair {base : Address} (c d : Invocation base) (sameLayout : layout c.cpu = layout d.cpu)
    (sites : List (Site × Nat)) (start : Nat) {s t : State} (written : List Operand)
    (left : Cursor base c.cpu s start) (right : Cursor base d.cpu t start)
    (canL : ReducedMemory (read (layout c.cpu)) s.mem written)
    (canR : ReducedMemory (read (layout d.cpu)) t.mem written)
    (checked : checkStages start sites = true)
    (init : initialized written (sites.map Prod.fst) = true)
    (legal : sites.all (fun stage => supported stage.1) = true) :
    ∃ outL outR events, events.length ≤ stageBudget sites ∧
      StagesResult base c.cpu s outL sites events ∧ StagesResult base d.cpu t outR sites events := by
  induction sites generalizing start s t written with
  | nil =>
    have stop : start = 224 := beq_iff_eq.mp checked
    subst start
    exact ⟨s, t, [], Nat.zero_le _, ⟨.nil _ left.live, .nil _, left, ⟨rfl,rfl,rfl,rfl⟩, fun _ _ _ _ => rfl⟩,
      ⟨.nil _ right.live, .nil _, right, ⟨rfl,rfl,rfl,rfl⟩, fun _ _ _ _ => rfl⟩⟩
  | cons pair rest ih =>
    rcases pair with ⟨site, offset⟩
    have afterCheck := checked
    simp only [checkStages, Bool.and_eq_true] at afterCheck
    simp only [List.map_cons, initialized, Bool.and_eq_true] at init
    simp only [List.all_cons, Bool.and_eq_true] at legal
    obtain ⟨e, enterL⟩ := dispatch left.pointers left.pc left.live c.alignedPC (left.context.loaded .wrapper) checked
    obtain ⟨f, enterR⟩ := dispatch right.pointers right.pc right.live d.alignedPC (right.context.loaded .wrapper) checked
    have sameSP : s.sp = t.sp := by rw [left.pointers.work, right.pointers.work, sameLayout]
    have headEq := enterL.public_trace enterR (left.pc.trans right.pc.symm) sameSP
    have ctxL := entry_context left.context enterL
    have ctxR := entry_context right.context enterR
    have inputL : Ready (layout c.cpu) (entered site offset s).mem site :=
      enterL.memory.symm ▸ Ready.of_initialized canL init.1.1 init.1.2
    have inputR : Ready (layout d.cpu) (entered site offset t).mem site :=
      enterR.memory.symm ▸ Ready.of_initialized canR init.1.1 init.1.2
    have writable : site.output.buffer ≠ .input := supported_writable legal.1
    obtain ⟨u, v, nested, bound, stepL, stepR⟩ :=
      child_pair c d site enterL.args enterR.args ctxL ctxR inputL inputR sameLayout legal.1
    have destWritable : site.destination.buffer ≠ .input := site.destination_noninput writable
    have returnL := stepL.returnPC.trans enterL.args.link
    have returnR := stepR.returnPC.trans enterR.args.link
    have ptrL := stepL.pointers enterL.args.pointers
    have ptrR := stepR.pointers enterR.args.pointers
    have fieldsL := advance_context c ctxL stepL destWritable
    have fieldsR := advance_context d ctxR stepR destWritable
    have checkedCopy : Checked (offset + 4) (afterCall site) := afterCheck.1.2
    obtain ⟨u', copiedL⟩ := finish_call c stepL returnL ptrL fieldsL checkedCopy
    obtain ⟨v', copiedR⟩ := finish_call d stepR returnR ptrR fieldsR checkedCopy
    have copyEq : copyTrace site u = copyTrace site v := copy_trace_public site
      (returnL.trans returnR.symm) (ptrL.work.trans (sameLayout ▸ ptrR.work.symm))
      (ptrL.result.trans (sameLayout ▸ ptrR.result.symm))
    have constantFrame (other : Invocation base) {entry returned out}
        (copy : AfterCallResult base other.cpu entry returned out site (offset + 4))
        (p : Address) (literal : constantMember base p) : out.mem.cells p = returned.mem.cells p := by
      apply copy.outside
      intro changed
      exact other.noConstantWrite p (writable_op other site.output writable p changed) literal
    have flowL : Step (read (layout c.cpu)) site s.mem u'.mem := enterL.memory ▸ copiedL.step
    have flowR : Step (read (layout d.cpu)) site t.mem v'.mem := enterR.memory ▸ copiedR.step
    have nextL : Cursor base c.cpu u' (offset + 4 + 4 * (afterCall site).length) :=
      ⟨copiedL.pc, copiedL.live, copiedL.pointers, fieldsL.advance copiedL.path (constantFrame c copiedL)⟩
    have nextR : Cursor base d.cpu v' (offset + 4 + 4 * (afterCall site).length) :=
      ⟨copiedR.pc, copiedR.live, copiedR.pointers, fieldsR.advance copiedR.path (constantFrame d copiedR)⟩
    obtain ⟨x, y, suffix, size, restL, restR⟩ :=
      ih _ (site.output :: written) nextL nextR (canL.next flowL writable) (canR.next flowR writable)
        afterCheck.2 init.2 legal.2
    have earlyL := stage_platform enterL stepL
    have earlyR := stage_platform enterR stepR
    have step_outside (other : Invocation base) {orig after : State} {path}
        (step : ChildResult base other.cpu orig after {site with output := site.destination} path)
        (p : Address) (noChild : ¬(layout other.cpu).child.Contains p)
        (noWork : ¬((layout other.cpu).region .temporary).Contains p)
        (noResult : ¬(outputArea other.cpu).Contains p) : after.mem.cells p = orig.mem.cells p := by
      apply step.outside p noChild
      intro hit
      have part := Operand.inside (valid_layout other) hit
      cases which : site.destination.buffer
      · exact destWritable which
      · exact noWork (which ▸ part)
      · exact noResult (by simpa only [outputArea, which] using part)
    have copy_outside (other : Invocation base) {entry returned out}
        (copy : AfterCallResult base other.cpu entry returned out site (offset + 4))
        (p : Address) (nw : ¬((layout other.cpu).region .temporary).Contains p)
        (nr : ¬(outputArea other.cpu).Contains p) : out.mem.cells p = returned.mem.cells p := by
      apply copy.outside
      intro hit
      have part := Operand.inside (valid_layout other) hit
      cases which : site.output.buffer
      · exact writable which
      · exact nw (which ▸ part)
      · exact nr (by simpa only [outputArea, which] using part)
    refine ⟨x, y, e ++ (nested ++ (copyTrace site u ++ suffix)), ?_, ?_, ?_⟩
    · have eSize := enterL.event_count
      simp only [stageBudget, List.map_cons, List.sum_cons, List.length_append,
        copy_trace_length] at size ⊢
      omega
    · exact ⟨enterL.walk.append (stepL.path.append (copiedL.path.append restL.path)), .cons flowL restL.flow, restL.cursor,
        ⟨restL.platform.1.trans ((copiedL.platform.regs 18#5 (by decide)).trans earlyL.1),
          restL.platform.2.1.trans (copiedL.platform.vectors.trans earlyL.2.1),
          restL.platform.2.2.1.trans (copiedL.platform.fpsr.trans earlyL.2.2.1),
          restL.platform.2.2.2.trans (copiedL.platform.threadPointer.trans earlyL.2.2.2)⟩,
        fun p nc nw nr => (restL.outside p nc nw nr).trans
          ((copy_outside c copiedL p nw nr).trans ((step_outside c stepL p nc nw nr).trans
          (congrArg (fun m : Arm64.Memory => m.cells p) enterL.memory)))⟩
    · rw [headEq, copyEq]
      exact ⟨enterR.walk.append (stepR.path.append (copiedR.path.append restR.path)), .cons flowR restR.flow, restR.cursor,
        ⟨restR.platform.1.trans ((copiedR.platform.regs 18#5 (by decide)).trans earlyR.1),
          restR.platform.2.1.trans (copiedR.platform.vectors.trans earlyR.2.1),
          restR.platform.2.2.1.trans (copiedR.platform.fpsr.trans earlyR.2.2.1),
          restR.platform.2.2.2.trans (copiedR.platform.threadPointer.trans earlyR.2.2.2)⟩,
        fun p nc nw nr => (restR.outside p nc nw nr).trans
          ((copy_outside d copiedR p nw nr).trans ((step_outside d stepR p nc nw nr).trans
          (congrArg (fun m : Arm64.Memory => m.cells p) enterR.memory)))⟩

end Crypto.BlsG2Affine.ARM64
