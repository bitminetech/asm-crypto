import Proofs.BlsFp12Square.ARMTail

namespace Crypto.BlsFp12Square.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted callerLeave run_append)
open Crypto.BlsFp6Neg (readFp2 readFp6 fp2Region fullRegion fp2_bytes_agree)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_outside)
open Crypto.BlsFp12Mul (whole coefficientAt coefficient_valid coefficient_inside fp6_bytes_agree element values)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

structure Result {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : values out.mem (layout c.cpu).result =
    reference (element c.cpu.mem (layout c.cpu).input)
  returns : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0
  outside : ∀ p, ¬(ARM64.stack c.cpu).Contains p → ¬(whole (layout c.cpu).result).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

theorem capture_outside {base : Word} (c : Invocation base) (h : Captured c.cpu (captured c.cpu))
    (p : Word) (outside : ¬(parent c.cpu).Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have delta := caller_outside_delta _ (parent_valid c) p outside
  rw [parent_base] at delta
  rw [h.memory]
  exact writeWords_outside _ _ _ 12 p delta

private theorem captured_input {base : Word} (c : Invocation base)
    (h : Captured c.cpu (captured c.cpu)) (i : Fin 2) :
    readFp6 (captured c.cpu).mem (coefficientAt (layout c.cpu).input i) =
      readFp6 c.cpu.mem (coefficientAt (layout c.cpu).input i) := by
  apply fp6_bytes_agree _ _ (coefficient_valid c.inputValid i)
  exact fun p h' => capture_outside c h p (fun frameHit => c.stackInput p
    ⟨parent_inside c p frameHit, coefficient_inside c.inputValid i p h'⟩)

structure Transcript (base : Word) (initial out : Arm64.State)
    (events : List InstructionObservation) : Prop where
  steps : ∃ body head middle tail,
    Crypto.Poly1305.ARM64.Replay (Image.wrapper.program base) initial capture head (captured initial) ∧
    StagesTrace base initial (captured initial) stages middle ∧
    Crypto.Poly1305.ARM64.Replay (Image.wrapper.program base) body (callerLeave 864) tail out ∧
    Pointers initial body ∧ body.pc = base + 176#64 ∧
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
  have sameInput := captured_input c cap
  have initialCanonical : CanonicalMemory (layout c.cpu) (captured c.cpu).mem [] true :=
    ⟨fun _ i => (sameInput i).symm ▸ c.inputCanonical i, fun _ empty => by cases empty⟩
  obtain ⟨s, innerEvents, body⟩ := run_stages c aligned stages 40 (captured c.cpu) [] true
    (first.loaded ⟨c.placed⟩) baseCtx cap.pointers (cap.live.trans c.live)
    (by rw [cap.pc, c.pc]) initialCanonical checked_bounds certified_stages fragments.2.1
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
      · exact c.resultConstants p ⟨resultHit, h⟩
      · exact c.resultSquared p ⟨resultHit, h⟩)
  have closed := finish c afterCtx body.pointers body.live (by
    intro p held
    have outputAway : ¬(whole (layout c.cpu).result).Contains p := fun h =>
      c.stackResult p ⟨parent_inside c p held, h⟩
    exact (body.outside p (parent_not_child c p held) (parent_not_work c p held) outputAway).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) cap.memory))
  obtain ⟨exitEvents, exit⟩ := fragment_replay fragments.2.2 body.cursor
    ((body.path.loaded (first.loaded ⟨c.placed⟩)).images .wrapper) (show (completed s).status = .Running from closed.live)
  have tail : LinkedExecution base s exitEvents (completed s) :=
    replay_linked (routine := .wrapper) exit (checkStraightLine_permitted fragments.2.2)
  have flow : Flow (layout c.cpu) plan (captured c.cpu).mem s.mem := by
    have stagesMap : stages.map Prod.fst = plan := rfl
    simpa only [stagesMap] using body.flow
  have hm := flow.value (layout_valid c)
  have inputUnchanged : element (captured c.cpu).mem (layout c.cpu).input =
      element c.cpu.mem (layout c.cpu).input := by
    unfold element
    have first : readFp6 (captured c.cpu).mem (layout c.cpu).input = readFp6 c.cpu.mem (layout c.cpu).input := by
      have eq := sameInput 0
      change readFp6 (captured c.cpu).mem ((layout c.cpu).input + 0#64) =
        readFp6 c.cpu.mem ((layout c.cpu).input + 0#64) at eq
      simpa only [BitVec.add_zero] using eq
    have second : readFp6 (captured c.cpu).mem ((layout c.cpu).input + 288#64) =
        readFp6 c.cpu.mem ((layout c.cpu).input + 288#64) := sameInput 1
    rw [first, second]
  rw [inputUnchanged] at hm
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

end Crypto.BlsFp12Square.ARM64
