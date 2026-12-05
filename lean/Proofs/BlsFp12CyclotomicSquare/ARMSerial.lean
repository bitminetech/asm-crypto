import Proofs.BlsFp12CyclotomicSquare.ARMTail
import Proofs.BlsFp12CyclotomicSquare.Correctness

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted callerLeave)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFp6Mul (fromFp2)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_outside)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open EthLib.Cryptography.Bls (Fp2 Fp12)

structure Result {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : ∀ i, (readFp2 out.mem ((Destination.output i).address (layout c.cpu))).values =
    fromFp2 (coefficients (reference (entryValue (layout c.cpu) c.cpu.mem)) i)
  returns : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0
  outside : ∀ p, ¬(ARM64.stack c.cpu).Contains p → ¬(layout c.cpu).resultRegion.Contains p →
    out.mem.cells p = c.cpu.mem.cells p

theorem capture_outside {base : Word} (c : Invocation base) (h : Captured c.cpu (captured c.cpu))
    (p : Word) (outside : ¬(parent c.cpu).Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have delta := caller_outside_delta _ (parent_valid c) p outside
  rw [parent_base] at delta
  rw [h.memory]
  exact writeWords_outside _ _ _ 12 p delta

theorem capture_preserves_input {base : Word} (c : Invocation base)
    (h : Captured c.cpu (captured c.cpu)) (i : Fin 6) :
    readFp2 (captured c.cpu).mem ((Operand.input i).address (layout c.cpu)) =
      readFp2 c.cpu.mem ((Operand.input i).address (layout c.cpu)) := by
  apply fp2_bytes_agree _ _
  · rw [Operand.fp2Region_address]
    exact (Operand.input i).valid (layout_valid c)
  · intro p hit
    rw [Operand.fp2Region_address] at hit
    apply capture_outside c h
    intro spills
    exact c.stackInput p ⟨parent_inside c p spills, (Operand.input i).inside (layout_valid c) p hit⟩

theorem capture_realizes {base : Word} (c : Invocation base) (h : Captured c.cpu (captured c.cpu)) :
    Realizes (layout c.cpu) (captured c.cpu).mem
      (initialValues (layout c.cpu).inPlace (entryValue (layout c.cpu) c.cpu.mem)) := by
  have entry := entry_realizes (layout c.cpu) c.cpu.mem c.inputCanonical
  refine ⟨entry.mode, ?_, ?_, ?_⟩
  · intro i
    rw [capture_preserves_input c h]
    exact entry.input i
  · intro i a impossible
    cases impossible
  · intro i a impossible
    cases impossible

theorem output_values {l : Layout} {m : Arm64.Memory} {v : Values} {result : Fp12}
    (memory : Realizes l m v) (value : v.result = some result) (i : Fin 6) :
    (readFp2 m ((Destination.output i).address l)).values = fromFp2 (coefficients result i) := by
  have runs : ∀ j, v.output j = some (coefficients result j) := by
    cases h0 : v.output 0
    · simp [Values.result, h0] at value
    cases h1 : v.output 1
    · simp [Values.result, h0, h1] at value
    cases h2 : v.output 2
    · simp [Values.result, h0, h1, h2] at value
    cases h3 : v.output 3
    · simp [Values.result, h0, h1, h2, h3] at value
    cases h4 : v.output 4
    · simp [Values.result, h0, h1, h2, h3, h4] at value
    cases h5 : v.output 5
    · simp [Values.result, h0, h1, h2, h3, h4, h5] at value
    rename_i a0 a1 a2 a3 a4 a5
    have equal : (⟨⟨a0, a1, a2⟩, ⟨a3, a4, a5⟩⟩ : Fp12) = result := by
      simpa [Values.result, h0, h1, h2, h3, h4, h5] using value
    subst result
    intro j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  exact memory.output i _ (runs i)

structure Transcript (base : Word) (initial out : Arm64.State)
    (events : List InstructionObservation) : Prop where
  steps : ∃ body head middle tail,
    Replay (Image.program base .wrapper) initial capture head (captured initial) ∧
    StagesTrace base initial (captured initial) stages middle ∧
    Replay (Image.program base .wrapper) body (callerLeave 768) tail out ∧
    Pointers initial body ∧ body.pc = base + 748#64 ∧
    Completed initial body out ∧ events = head ++ (middle ++ tail)

attribute [local irreducible] runDecoded

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8500000 in
theorem serial {base : Word} (c : Invocation base) (aligned : base.toNat % 4 = 0)
    (member : InSubgroup (entryValue (layout c.cpu) c.cpu.mem)) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ Result c out ∧ Transcript base c.cpu out events := by
  have cap := capture_effect c
  obtain ⟨enterEvents, header⟩ := fragment_replay fragments.1
    (show c.cpu.pc = base + BitVec.ofNat 64 0 by simpa using c.pc)
    (c.placed .wrapper) (cap.live.trans c.live)
  have first : LinkedExecution base c.cpu enterEvents (captured c.cpu) :=
    Crypto.ARM64.Linked.replay_linked (imageAt := Image.program base) (routine := .wrapper) header (checkStraightLine_permitted fragments.1)
  have baseCtx := (initial_context c).advance c first (by
    intro p h; apply capture_outside c cap
    intro frameHit
    rcases h with h | h
    · exact c.stackConstants p ⟨parent_inside c p frameHit, h⟩
    · exact c.stackSquared p ⟨parent_inside c p frameHit, h⟩)
  let input := entryValue (layout c.cpu) c.cpu.mem
  let values := initialValues (layout c.cpu).inPlace input
  have answer := plan_coefficient_square (layout c.cpu).inPlace input
  rw [coefficient_square_correct input member] at answer
  cases ev : runPlan values plan with
  | none =>
    change (runPlan values plan).bind Values.result = _ at answer
    rw [ev] at answer
    cases answer
  | some final =>
    have finResult : final.result = some (reference input) := by
      change (runPlan values plan).bind Values.result = _ at answer
      simpa only [ev, Option.bind_some] using answer
    have evalStages : runPlan values (stages.map Prod.fst) = some final := ev
    have loaded : Loaded base c.cpu := ⟨c.placed⟩
    obtain ⟨s, innerEvents, body⟩ := run_stages c aligned stages 40 (captured c.cpu) values final
      (loaded.advance first) baseCtx cap.pointers (cap.live.trans c.live)
      (by rw [cap.pc, c.pc]) (capture_realizes c cap) checked_site_bounds evalStages fragments.2.1
    have afterCtx := baseCtx.advance c body.path (by
      intro p h
      apply body.outside p
      · intro hit
        exact h.elim (fun pool => c.stackConstants p ⟨hit, pool⟩) (fun sq => c.stackSquared p ⟨hit, sq⟩)
      · intro hit
        exact h.elim (fun pool => c.resultConstants p ⟨hit, pool⟩) (fun sq => c.resultSquared p ⟨hit, sq⟩))
    have complete := finish c afterCtx body.pointers body.live
      (fun p pIn => (body.saved p pIn).trans (congrArg (·.cells p) cap.memory))
    let out := completed s
    obtain ⟨leaveEvents, trailer⟩ := fragment_replay fragments.2.2 body.pc
      ((loaded.advance first).advance body.path |>.images .wrapper) complete.live
    have last : LinkedExecution base s leaveEvents out :=
      Crypto.ARM64.Linked.replay_linked (imageAt := Image.program base) (routine := .wrapper) trailer (checkStraightLine_permitted fragments.2.2)
    have platform := decoded_register_frame (fun n => n == 18) capture c.cpu (by decide +kernel)
    refine ⟨out, enterEvents ++ (innerEvents ++ leaveEvents), first.append (body.path.append last), ?_, ?_⟩
    · refine ⟨?_, complete.pc, complete.sp, complete.live, complete.saved, ?_, ?_⟩
      · intro i
        rw [complete.value]
        exact output_values body.values finResult i
      · exact ⟨complete.platform.1.trans (body.platform.1.trans (platform.regs 18#5 (by decide))),
          complete.platform.2.1.trans (body.platform.2.1.trans platform.vectors),
          complete.platform.2.2.1.trans (body.platform.2.2.1.trans platform.fpsr),
          complete.platform.2.2.2.trans (body.platform.2.2.2.trans platform.threadPointer)⟩
      · intro p outsideStack outsideResult
        rw [complete.value]
        exact (body.outside p outsideStack outsideResult).trans
          (capture_outside c cap p (fun hit => outsideStack (parent_inside c p hit)))
    · exact ⟨s, enterEvents, innerEvents, leaveEvents, header, body.trace, trailer,
        body.pointers, body.pc, complete, rfl⟩

end Crypto.BlsFp12CyclotomicSquare.ARM64
