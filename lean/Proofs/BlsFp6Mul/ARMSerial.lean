import Proofs.BlsFp6Mul.ARMTail

namespace Crypto.BlsFp6Mul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted callerLeave run_append)
open Crypto.BlsFp6Neg (readFp2 readFp6 fp2Region fullRegion fp2_bytes_agree)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_outside)
open Crypto.BlsFp12Conjugate (copied_outside)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

structure Result {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : (readFp6 out.mem (layout c.cpu).result).values =
    ethlibReference (readFp6 c.cpu.mem (layout c.cpu).left).bytes
      (readFp6 c.cpu.mem (layout c.cpu).right).bytes
  returns : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0
  outside : ∀ p, ¬(ARM64.stack c.cpu).Contains p → ¬(fullRegion (layout c.cpu).result).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

theorem capture_outside {base : Word} (c : Invocation base) (h : Captured c.cpu (captured c.cpu))
    (p : Word) (outside : ¬(parent c.cpu).Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have delta := caller_outside_delta _ (parent_valid c) p outside
  rw [parent_base] at delta
  rw [h.memory]
  exact writeWords_outside _ _ _ 12 p delta

private theorem read_coefficients (m : Arm64.Memory) (p : Word) (i : Fin 3) :
    (readFp2 m (inputAddress p i)).values = coefficients (readFp6 m p).bytes i := by
  fin_cases i <;> simp only [coefficients, BlsFp6Neg.Coefficients.bytes, readFp6,
    BlsFp6Neg.gatherFp6, BlsFp6Neg.coefficientRegion, inputAddress] <;>
    simp only [BlsFp6MulV.representative, BlsFp2Add.Coefficients.bytes,
      BlsFp2Add.Coefficients.values, BlsFpNeg.ofLE_words, BlsFp6Neg.coefficientOffset] <;> rfl

private theorem captured_inputs {base : Word} (c : Invocation base)
    (h : Captured c.cpu (captured c.cpu)) :
    (∀ i, read (layout c.cpu) (captured c.cpu).mem (.left i) =
      coefficients (readFp6 c.cpu.mem (layout c.cpu).left).bytes i) ∧
    (∀ i, read (layout c.cpu) (captured c.cpu).mem (.right i) =
      coefficients (readFp6 c.cpu.mem (layout c.cpu).right).bytes i) := by
  have pointer (a : Operand) (avoid : ∀ p, (fp2Region (a.resolve (layout c.cpu))).Contains p →
      ¬(parent c.cpu).Contains p) :
      read (layout c.cpu) (captured c.cpu).mem a = read (layout c.cpu) c.cpu.mem a := by
    apply congrArg BlsFp2Add.Coefficients.values
    exact fp2_bytes_agree _ _ (operand_valid (layout_valid c) a)
      (fun p h' => capture_outside c h p (avoid p h'))
  constructor
  · intro i
    exact (pointer (.left i) (fun p h' parentHit => c.stackLeft p
      ⟨parent_inside c p parentHit, operand_inside (layout_valid c) (.left i) p h'⟩)).trans
        (read_coefficients _ _ i)
  · intro i
    exact (pointer (.right i) (fun p h' parentHit => c.stackRight p
      ⟨parent_inside c p parentHit, operand_inside (layout_valid c) (.right i) p h'⟩)).trans
        (read_coefficients _ _ i)

structure Transcript (base : Word) (initial out : Arm64.State)
    (events : List InstructionObservation) : Prop where
  steps : ∃ body head middle tail,
    Crypto.Poly1305.ARM64.Replay (Image.wrapper.program base) initial capture head (captured initial) ∧
    StagesTrace base initial (captured initial) stages middle ∧
    Crypto.Poly1305.ARM64.Replay (Image.wrapper.program base) body (copyArgs ++ copy ++ callerLeave 768) tail out ∧
    Pointers initial body ∧ body.pc = base + 404#64 ∧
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
    (by rw [cap.pc, c.pc]) values checked_bounds initialized_plan fragments.2.1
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
      · exact c.stackSquared p ⟨work_inside c p workHit, h⟩)
  have closed := finish c afterCtx body.pointers body.live (by
    intro p held
    exact (body.outside p (parent_not_child c p held) (parent_not_work c p held)).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) cap.memory))
  have finishDecoded : runDecoded (copyArgs ++ copy ++ callerLeave 768) s = completed s := by
    rw [run_append, run_append]; rfl
  obtain ⟨exitEvents, exit⟩ := fragment_replay fragments.2.2 body.cursor
    ((body.path.loaded (first.loaded ⟨c.placed⟩)).images .wrapper) (finishDecoded.symm ▸ closed.live)
  have exactExit := exit
  rw [finishDecoded] at exactExit
  have tail : LinkedExecution base s exitEvents (completed s) :=
    replay_linked (routine := .wrapper) exactExit (checkStraightLine_permitted fragments.2.2)
  have flow : Flow (layout c.cpu) plan (captured c.cpu).mem s.mem := by
    have stagesMap : stages.map Prod.fst = plan := by decide +kernel
    simpa only [stagesMap] using body.flow
  have hm := flow_reference (layout_valid c) flow _ _ c.leftCanonical c.rightCanonical left right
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
    exact (copied_outside _ _ _ 36 c.resultValid p outAway).trans
      ((body.outside p (fun h => stackAway (child_inside c p h)) (fun h => stackAway (work_inside c p h))).trans
        (capture_outside c cap p (fun h => stackAway (parent_inside c p h))))

  · exact ⟨s, enterEvents, innerEvents, exitEvents, header, body.trace, exactExit, body.pointers, body.cursor, closed, rfl⟩

end Crypto.BlsFp6Mul.ARM64
