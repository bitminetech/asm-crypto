import Proofs.BlsFp12Mul.ARMTail

namespace Crypto.BlsFp12Mul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted callerLeave run_append)
open Crypto.BlsFp6Neg (readFp2 readFp6 fp2Region fullRegion fp2_bytes_agree)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_outside)
open Crypto.BlsFp12Conjugate (copied_outside)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

structure Result {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : values out.mem (layout c.cpu).result =
    reference (element c.cpu.mem (layout c.cpu).left) (element c.cpu.mem (layout c.cpu).right)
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

private theorem captured_inputs {base : Word} (c : Invocation base)
    (h : Captured c.cpu (captured c.cpu)) :
    (∀ i, readFp6 (captured c.cpu).mem (coefficientAt (layout c.cpu).left i) =
      readFp6 c.cpu.mem (coefficientAt (layout c.cpu).left i)) ∧
    (∀ i, readFp6 (captured c.cpu).mem (coefficientAt (layout c.cpu).right i) =
      readFp6 c.cpu.mem (coefficientAt (layout c.cpu).right i)) := by
  constructor
  · intro i
    apply fp6_bytes_agree _ _ (coefficient_valid c.leftValid i)
    exact fun p h' => capture_outside c h p (fun frameHit => c.stackLeft p
      ⟨parent_inside c p frameHit, coefficient_inside c.leftValid i p h'⟩)
  · intro i
    apply fp6_bytes_agree _ _ (coefficient_valid c.rightValid i)
    exact fun p h' => capture_outside c h p (fun frameHit => c.stackRight p
      ⟨parent_inside c p frameHit, coefficient_inside c.rightValid i p h'⟩)

structure Transcript (base : Word) (initial out : Arm64.State)
    (events : List InstructionObservation) : Prop where
  steps : ∃ body head middle tail,
    Crypto.Poly1305.ARM64.Replay (Image.wrapper.program base) initial capture head (captured initial) ∧
    StagesTrace base initial (captured initial) stages middle ∧
    Crypto.Poly1305.ARM64.Replay (Image.wrapper.program base) body (copyArgs ++ copy ++ callerLeave 1152) tail out ∧
    Pointers initial body ∧ body.pc = base + 184#64 ∧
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
  obtain ⟨left, right⟩ := captured_inputs c cap
  have values : CanonicalMemory (layout c.cpu) (captured c.cpu).mem [] :=
    ⟨fun i => (left i).symm ▸ c.leftCanonical i,
      fun i => (right i).symm ▸ c.rightCanonical i, fun _ empty => by cases empty⟩
  obtain ⟨s, innerEvents, body⟩ := run_stages c aligned stages 44 (captured c.cpu) []
    (first.loaded ⟨c.placed⟩) baseCtx cap.pointers (cap.live.trans c.live)
    (by rw [cap.pc, c.pc]) values checked_bounds certified_stages fragments.2.1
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
      · exact c.resultConstants p ⟨coefficient_inside c.resultValid 0 p (by simpa [coefficientAt] using resultHit), h⟩
      · exact c.resultSquared p ⟨coefficient_inside c.resultValid 0 p (by simpa [coefficientAt] using resultHit), h⟩)
  have closed := finish c afterCtx body.pointers body.live (by
    intro p held
    have outputAway : ¬(fullRegion (layout c.cpu).result).Contains p := fun h =>
      c.stackResult p ⟨parent_inside c p held, coefficient_inside c.resultValid 0 p (by simpa [coefficientAt] using h)⟩
    exact (body.outside p (parent_not_child c p held) (parent_not_work c p held) outputAway).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) cap.memory))
  have finishDecoded : runDecoded (copyArgs ++ copy ++ callerLeave 1152) s = completed s := by
    rw [run_append, run_append]; rfl
  obtain ⟨exitEvents, exit⟩ := fragment_replay fragments.2.2 body.cursor
    ((body.path.loaded (first.loaded ⟨c.placed⟩)).images .wrapper) (finishDecoded.symm ▸ closed.live)
  have exactExit := exit
  rw [finishDecoded] at exactExit
  have tail : LinkedExecution base s exitEvents (completed s) :=
    replay_linked (routine := .wrapper) exactExit (checkStraightLine_permitted fragments.2.2)
  have flow : Flow (layout c.cpu) plan (captured c.cpu).mem s.mem := by
    have stagesMap : stages.map Prod.fst = plan := rfl
    simpa only [stagesMap] using body.flow
  have hm := flow_result (layout_valid c) flow
  have leftUnchanged : element (captured c.cpu).mem (layout c.cpu).left =
      element c.cpu.mem (layout c.cpu).left := by
    unfold element
    rw [show readFp6 (captured c.cpu).mem (layout c.cpu).left = _ from by simpa [coefficientAt] using left 0]
    have second : readFp6 (captured c.cpu).mem ((layout c.cpu).left + 288#64) =
        readFp6 c.cpu.mem ((layout c.cpu).left + 288#64) := left 1
    rw [second]
  have rightUnchanged : element (captured c.cpu).mem (layout c.cpu).right =
      element c.cpu.mem (layout c.cpu).right := by
    unfold element
    rw [show readFp6 (captured c.cpu).mem (layout c.cpu).right = _ from by simpa [coefficientAt] using right 0]
    have second : readFp6 (captured c.cpu).mem ((layout c.cpu).right + 288#64) =
        readFp6 c.cpu.mem ((layout c.cpu).right + 288#64) := right 1
    rw [second]
  rw [leftUnchanged, rightUnchanged] at hm
  have capturePlatform := decoded_register_frame (fun n => n == 18) capture c.cpu (by decide +kernel)
  refine ⟨completed s, enterEvents ++ (innerEvents ++ exitEvents), first.append (body.path.append tail),
    ⟨?_, closed.pc, closed.sp, closed.live, closed.saved, ?_, ?_⟩, ?_⟩
  · rw [closed.value]
    exact (commit_value (layout_valid c) s.mem).trans hm
  · exact ⟨closed.platform.1.trans (body.platform.1.trans (capturePlatform.regs 18#5 (by decide))),
      closed.platform.2.1.trans (body.platform.2.1.trans capturePlatform.vectors),
      closed.platform.2.2.1.trans (body.platform.2.2.1.trans capturePlatform.fpsr),
      closed.platform.2.2.2.trans (body.platform.2.2.2.trans capturePlatform.threadPointer)⟩
  · intro p stackAway outAway
    rw [closed.value]
    exact (copied_outside _ _ _ 36 (high_valid c) p (fun h => outAway (high_inside c p h))).trans
      ((body.outside p (fun h => stackAway (child_inside c p h)) (fun h => stackAway (work_inside c p h))
        (fun h => outAway (coefficient_inside c.resultValid 0 p (by simpa [coefficientAt] using h)))).trans
        (capture_outside c cap p (fun h => stackAway (parent_inside c p h))))

  · exact ⟨s, enterEvents, innerEvents, exitEvents, header, body.trace, exactExit, body.pointers, body.cursor, closed, rfl⟩

end Crypto.BlsFp12Mul.ARM64
