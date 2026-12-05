import Proofs.BlsFp12MulLine.ARMTail

namespace Crypto.BlsFp12MulLine.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted callerLeave run_append)
open Crypto.BlsFp6Neg (readFp2 readFp6 fp2Region fullRegion fp2_bytes_agree)
open Crypto.BlsFp12MulLine (readLine)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_outside)
open Crypto.BlsFp12Mul (whole coefficientAt coefficient_valid coefficient_inside fp6_bytes_agree element values)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

structure Result {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : values out.mem (layout c.cpu).accumulator =
    reference (element c.cpu.mem (layout c.cpu).accumulator) (readLine (layout c.cpu) c.cpu.mem)
  returns : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0
  outside : ∀ p, ¬(ARM64.stack c.cpu).Contains p → ¬(layout c.cpu).stateRegion.Contains p →
    out.mem.cells p = c.cpu.mem.cells p

theorem capture_outside {base : Word} (c : Invocation base) (h : Captured c.cpu (captured c.cpu))
    (p : Word) (outside : ¬(parent c.cpu).Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have delta := caller_outside_delta _ (parent_valid c) p outside
  rw [parent_base] at delta
  rw [h.memory]
  exact writeWords_outside _ _ _ 12 p delta

private theorem state_capture {base : Word} (c : Invocation base)
    (h : Captured c.cpu (captured c.cpu)) (p : Word)
    (inside : (layout c.cpu).stateRegion.Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p :=
  capture_outside c h p (fun frameHit => c.stackState p ⟨parent_inside c p frameHit, inside⟩)

private theorem line_capture {base : Word} (c : Invocation base)
    (h : Captured c.cpu (captured c.cpu)) (p : Word)
    (inside : (layout c.cpu).lineRegion.Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p :=
  capture_outside c h p (fun frameHit => c.stackLine p ⟨parent_inside c p frameHit, inside⟩)

private theorem captured_pair {base : Word} (c : Invocation base) (h : Captured c.cpu (captured c.cpu))
    (a : Operand) (held : ∀ p, (a.cover (layout c.cpu)).Contains p →
      (captured c.cpu).mem.cells p = c.cpu.mem.cells p) :
    readFp2 (captured c.cpu).mem (a.address (layout c.cpu)) = readFp2 c.cpu.mem (a.address (layout c.cpu)) :=
  fp2_bytes_agree _ _ (a.valid (layout_valid c)) fun p hit => held p (a.inside (layout_valid c) p hit)

private theorem captured_value {base : Word} (c : Invocation base) (h : Captured c.cpu (captured c.cpu)) :
    element (captured c.cpu).mem (layout c.cpu).accumulator = element c.cpu.mem (layout c.cpu).accumulator := by
  have same (i : Fin 2) :
      readFp6 (captured c.cpu).mem ((Fp6Slot.accumulator i).address (layout c.cpu)) =
        readFp6 c.cpu.mem ((Fp6Slot.accumulator i).address (layout c.cpu)) :=
    fp6_bytes_agree _ _ ((Fp6Slot.accumulator i).valid (layout_valid c))
      (fun p hit => state_capture c h p ((Fp6Slot.accumulator i).inside (layout_valid c) p hit))
  have low := same 0
  change readFp6 (captured c.cpu).mem ((layout c.cpu).accumulator + 0#64) =
    readFp6 c.cpu.mem ((layout c.cpu).accumulator + 0#64) at low
  rw [BitVec.add_zero] at low
  have high : readFp6 (captured c.cpu).mem ((layout c.cpu).accumulator + 288#64) =
    readFp6 c.cpu.mem ((layout c.cpu).accumulator + 288#64) := same 1
  unfold element
  rw [low, high]

private theorem captured_line {base : Word} (c : Invocation base) (h : Captured c.cpu (captured c.cpu)) :
    readLine (layout c.cpu) (captured c.cpu).mem = readLine (layout c.cpu) c.cpu.mem := by
  have same (i : Fin 3) := captured_pair c h (.line i) (line_capture c h)
  have low := same 0
  change readFp2 (captured c.cpu).mem ((layout c.cpu).line + 0#64) =
    readFp2 c.cpu.mem ((layout c.cpu).line + 0#64) at low
  rw [BitVec.add_zero] at low
  have mid : readFp2 (captured c.cpu).mem ((layout c.cpu).line + 96#64) =
    readFp2 c.cpu.mem ((layout c.cpu).line + 96#64) := same 1
  have high : readFp2 (captured c.cpu).mem ((layout c.cpu).line + 192#64) =
    readFp2 c.cpu.mem ((layout c.cpu).line + 192#64) := same 2
  unfold readLine
  rw [low, mid, high]

private theorem initial_canonical {base : Word} (c : Invocation base) (h : Captured c.cpu (captured c.cpu)) :
    Canonical (layout c.cpu) (captured c.cpu).mem [] := by
  intro a ready
  cases a with
  | line i =>
    rw [captured_pair c h (.line i) (line_capture c h)]
    exact c.lineCanonical i
  | writable d =>
    cases d with
    | accumulator i =>
      rw [captured_pair c h (.writable (.accumulator i)) (state_capture c h)]
      exact c.stateCanonical i
    | scratch i => cases ready

structure Transcript (base : Word) (initial out : Arm64.State)
    (events : List InstructionObservation) : Prop where
  steps : ∃ body head middle tail,
    Crypto.Poly1305.ARM64.Replay (Image.wrapper.program base) initial capture head (captured initial) ∧
    StagesTrace base initial (captured initial) stages middle ∧
    Crypto.Poly1305.ARM64.Replay (Image.wrapper.program base) body (callerLeave 1344) tail out ∧
    Pointers initial body ∧ body.pc = base + 568#64 ∧
    Completed initial body out ∧ events = head ++ (middle ++ tail)

attribute [local irreducible] runDecoded

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8500000 in
theorem serial {base : Word} (c : Invocation base) (aligned : base.toNat % 4 = 0) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ Result c out ∧ Transcript base c.cpu out events := by
  have cap := capture_effect c
  obtain ⟨enterEvents, header⟩ := fragment_replay fragments.1
    (show c.cpu.pc = base + BitVec.ofNat 64 0 by simpa using c.pc)
    (c.placed .wrapper) (cap.live.trans c.live)
  have first : LinkedExecution base c.cpu enterEvents (captured c.cpu) :=
    replay_linked (routine := .wrapper) header (checkStraightLine_permitted fragments.1)
  have baseCtx := (initial_context c).advance c first (by
    intro p h; apply capture_outside c cap
    intro frameHit
    rcases h with h | h
    · exact c.stackConstants p ⟨parent_inside c p frameHit, h⟩
    · exact c.stackSquared p ⟨parent_inside c p frameHit, h⟩)
  have canonical := initial_canonical c cap
  obtain ⟨s, innerEvents, body⟩ := run_stages c aligned stages 40 (captured c.cpu) []
    (first.loaded ⟨c.placed⟩) baseCtx cap.pointers (cap.live.trans c.live)
    (by rw [cap.pc, c.pc]) canonical checked_bounds stages_initialized fragments.2.1
  have afterCtx := baseCtx.advance c body.path (by
    intro p h
    apply body.outside p
    · intro childHit
      rcases h with h | h
      · exact c.stackConstants p ⟨child_inside c p childHit, h⟩
      · exact c.stackSquared p ⟨child_inside c p childHit, h⟩
    · intro workHit
      rcases h with h | h
      · exact c.stackConstants p ⟨work_inside c p workHit, h⟩
      · exact c.stackSquared p ⟨work_inside c p workHit, h⟩
    · intro resultHit
      rcases h with h | h
      · exact c.stateConstants p ⟨resultHit, h⟩
      · exact c.stateSquared p ⟨resultHit, h⟩)
  have closed := finish c afterCtx body.pointers body.live (by
    intro p held
    have outputAway : ¬(layout c.cpu).stateRegion.Contains p := fun h =>
      c.stackState p ⟨parent_inside c p held, h⟩
    exact (body.outside p (parent_not_child c p held) (parent_not_work c p held) outputAway).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) cap.memory))
  obtain ⟨exitEvents, exit⟩ := fragment_replay fragments.2.2 body.cursor
    ((body.path.loaded (first.loaded ⟨c.placed⟩)).images .wrapper) (show (completed s).status = .Running from closed.live)
  have tail : LinkedExecution base s exitEvents (completed s) :=
    replay_linked (routine := .wrapper) exit (checkStraightLine_permitted fragments.2.2)
  have flow : Flow (layout c.cpu) plan (captured c.cpu).mem s.mem := stages_plan ▸ body.flow
  have hm := flow.value (layout_valid c) canonical
  rw [captured_value c cap, captured_line c cap] at hm
  have capturePlatform := decoded_register_frame (fun n => n == 18) capture c.cpu (by decide +kernel)
  refine ⟨completed s, enterEvents ++ (innerEvents ++ exitEvents), first.append (body.path.append tail),
    ⟨?_, closed.pc, closed.sp, closed.live, closed.saved, ?_, ?_⟩, ?_⟩
  · rw [closed.value]
    exact hm
  · exact ⟨closed.platform.1.trans (body.platform.1.trans (capturePlatform.regs 18#5 (by decide))),
      closed.platform.2.1.trans (body.platform.2.1.trans capturePlatform.vectors),
      closed.platform.2.2.1.trans (body.platform.2.2.1.trans capturePlatform.fpsr),
      closed.platform.2.2.2.trans (body.platform.2.2.2.trans capturePlatform.threadPointer)⟩
  · intro p stackAway outAway
    rw [closed.value]
    exact (body.outside p (fun h => stackAway (child_inside c p h))
      (fun h => stackAway (work_inside c p h)) outAway).trans
      (capture_outside c cap p (fun h => stackAway (parent_inside c p h)))

  · exact ⟨s, enterEvents, innerEvents, exitEvents, header, body.trace, exit, body.pointers, body.cursor, closed, rfl⟩

end Crypto.BlsFp12MulLine.ARM64
