import Proofs.BlsFp6Mul.ARMChild
import Proofs.BlsFp6Mul.ARMDispatch
import Proofs.BlsFp6Mul.Commit

namespace Crypto.BlsFp6Mul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (fp2Region)

def Operand.initialized (written : List (Fin 8)) : Operand → Bool
  | .left _ | .right _ => true
  | .scratch i => written.contains i

def initialized : List (Fin 8) → List (Site × Nat) → Bool
  | _, [] => true
  | written, (site, _) :: tail =>
    (Operand.initialized written (Operation.firstArg site.operation)) &&
      ((Operation.secondArg site.operation).all (Operand.initialized written)) &&
      initialized (site.output :: written) tail

theorem initialized_plan : initialized [] stages = true := by decide +kernel

structure CanonicalMemory (l : Layout) (mem : Arm64.Memory) (written : List (Fin 8)) : Prop where
  left : ∀ i, reduced (read l mem (.left i))
  right : ∀ i, reduced (read l mem (.right i))
  scratch : ∀ i, i ∈ written → reduced (read l mem (.scratch i))

private theorem CanonicalMemory.read_ready {l mem written} (h : CanonicalMemory l mem written)
    (a : Operand) (held : Operand.initialized written a = true) : reduced (read l mem a) := by
  cases a
  · exact h.left _
  · exact h.right _
  · exact h.scratch _ (List.contains_iff_mem.mp held)

private theorem concrete_reduced (l : Layout) (m : Arm64.Memory) (op : Operation) :
    reduced (op.concrete l m) := by
  cases op
  · exact product_reduced _ _
  · exact add_reduced _ _
  · exact subtract_reduced _ _
  · exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

private theorem CanonicalMemory.after_step {l m n written site} (h : CanonicalMemory l m written)
    (valid : l.Valid) (step : Step l site m n) : CanonicalMemory l n (site.output :: written) := by
  refine ⟨fun i => step.keeps valid (.left i) (by intro bad; cases bad) ▸ h.left i,
    fun i => step.keeps valid (.right i) (by intro bad; cases bad) ▸ h.right i, ?_⟩
  intro i held
  by_cases atOutput : i = site.output
  · subst i
    rw [step.value]
    exact concrete_reduced _ _ _
  · rw [step.keeps valid (.scratch i) (fun h => atOutput (Operand.scratch.inj h))]
    exact h.scratch _ ((List.mem_cons.mp held).resolve_left atOutput)

inductive StagesTrace (base : Word) (initial : Arm64.State) :
    Arm64.State → List (Site × Nat) → List InstructionObservation → Prop where
  | nil (s) : StagesTrace base initial s [] []
  | cons {s next : Arm64.State} {site : Site} {offset : Nat} {rest : List (Site × Nat)}
      {head nested tail : List InstructionObservation}
      (pointers : Pointers initial s) (i : Nat) (pc : s.pc = base + BitVec.ofNat 64 i)
      (certificate : checkStages i ((site, offset) :: rest) = true)
      (call : Dispatch base initial s site offset head)
      (child : ChildTrace base (entered site offset s) next site.operation nested)
      (more : StagesTrace base initial next rest tail) :
      StagesTrace base initial s ((site, offset) :: rest) (head ++ (nested ++ tail))

structure StageResult (base : Word) (initial curr out : Arm64.State) (sites : List (Site × Nat))
    (events : List InstructionObservation) : Prop where
  path : LinkedExecution base curr events out
  trace : StagesTrace base initial curr sites events
  flow : Flow (layout initial) (sites.map Prod.fst) curr.mem out.mem
  pointers : Pointers initial out
  cursor : out.pc = base + 404#64
  live : out.status = .Running
  platform : out.readReg64 .x18 = curr.readReg64 .x18 ∧
    out.vregs = curr.vregs ∧ out.fpsr = curr.fpsr ∧ out.tpidrEl0 = curr.tpidrEl0
  outside : ∀ p, ¬ (layout initial).child.Contains p → ¬(workRegion (layout initial)).Contains p →
    out.mem.cells p = curr.mem.cells p

theorem run_stages {base : Word} (c : Invocation base) (aligned : base.toNat % 4 = 0)
    (sites : List (Site × Nat)) (i : Nat) (curr : Arm64.State) (written : List (Fin 8))
    (loaded : Loaded base curr) (ctx : Context base c.cpu curr)
    (pointers : Pointers c.cpu curr) (live : curr.status = .Running)
    (pc : curr.pc = base + BitVec.ofNat 64 i) (can : CanonicalMemory (layout c.cpu) curr.mem written)
    (bounds : siteBounds sites = true) (init : initialized written sites = true)
    (certified : checkStages i sites = true) :
    ∃ out events, StageResult base c.cpu curr out sites events := by
  induction sites generalizing i curr written with
  | nil =>
    have atTail : i = 404 := beq_iff_eq.mp certified
    exact ⟨curr, [], .nil curr live, .nil _, .nil _, pointers, atTail ▸ pc, live,
      ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩
  | cons pair rest ih =>
    rcases pair with ⟨site, offset⟩
    have body := certified
    simp only [checkStages, Bool.and_eq_true, beq_iff_eq] at body
    simp only [siteBounds, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at bounds
    simp only [initialized, Bool.and_eq_true] at init
    obtain ⟨callEvents, call⟩ := dispatch c loaded pointers live pc aligned bounds.1 certified
    let child := entered site offset curr
    have innerCtx : Context base c.cpu child :=
      ctx.advance c call.path (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) call.memory)
    have ready : ReducedInputs (layout c.cpu) child.mem site.operation := by
      refine ⟨?_, ?_⟩
      · rw [call.memory]; exact can.read_ready _ init.1.1
      · intro b selected
        rw [call.memory]
        apply can.read_ready
        simpa only [selected, Option.all_some] using init.1.2
    obtain ⟨after, childEvents, result⟩ :=
      child_execution c site (call.path.loaded loaded) innerCtx call.located ready
    have writtenHere : Step (layout c.cpu) site curr.mem after.mem := call.memory ▸ result.step
    obtain ⟨out, events, tail⟩ := ih _ after (site.output :: written)
      (result.path.loaded (call.path.loaded loaded)) (innerCtx.after_call c result.path result.step)
      (result.pointers call.pointers) result.live (result.ret.trans call.link)
      (can.after_step (layout_valid c) writtenHere) bounds.2 init.2 body.2
    refine ⟨out, callEvents ++ (childEvents ++ events), call.path.append (result.path.append tail.path),
      .cons pointers i pc certified call result.trace tail.trace, .step writtenHere tail.flow, tail.pointers, tail.cursor, tail.live, ?_, ?_⟩
    · have frame := dispatch_frame site offset curr
      exact ⟨tail.platform.1.trans ((result.registers.regs 18#5 (by decide)).trans frame.1),
        tail.platform.2.1.trans (result.registers.vectors.trans frame.2.1),
        tail.platform.2.2.1.trans (result.registers.fpsr.trans frame.2.2.1),
        tail.platform.2.2.2.trans (result.registers.threadPointer.trans frame.2.2.2)⟩
    · intro p childAway workAway
      exact (tail.outside p childAway workAway).trans (writtenHere.cells p childAway
        (fun h => workAway (operand_inside (layout_valid c) (.scratch site.output) p h)))

end Crypto.BlsFp6Mul.ARM64
