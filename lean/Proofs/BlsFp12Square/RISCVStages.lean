import Proofs.BlsFp12Square.RISCVRotate
import Proofs.BlsFp12Square.Ready

namespace Crypto.BlsFp12Square.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.BlsFp6Neg (readFp6 fullRegion)
open Crypto.BlsFp12Mul (whole coefficientAt coefficient_inside validated_output)

inductive ChildTrace (s : CPU) : Operation → List (List Access) → Prop where
  | multiply {events p} {a b : Operand}
      (inv : BlsFp6Mul.RISCV64.Invocation p)
      (initial : inv.cpu = BlsFp6Mul.RISCV64.view (BlsFp6Mul.RISCV64.parameters s) s)
      (observed : BlsFp6Mul.RISCV64.Transcript inv.cpu events) :
      ChildTrace s (.multiply a b) events
  | add {a b : Operand} (boundary : BlsFp6Add.RISCV64.Boundary s) :
      ChildTrace s (.add a b) (BlsFp6Add.RISCV64.observation s)
  | subtract {a b : Operand} (boundary : BlsFp6Sub.RISCV64.Boundary s) :
      ChildTrace s (.subtract a b) (BlsFp6Sub.RISCV64.observation s)
  | rotate {a : Operand} (boundary : BlsFp6MulV.RISCV64.Boundary s) (run : BlsFp6MulV.RISCV64.Run s) :
      ChildTrace s (.rotate a) (BlsFp6MulV.RISCV64.observation s)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
theorem child_execution {base : Addr} (c : Invocation base) {s : CPU} (site : Site)
    (placed : Placed c.cpu s) (ctx : Context c.cpu s) (here : Located c.cpu s site)
    (ready : Ready (layout c.cpu) s.mem site.operation) (supported : supportedSite site) :
    ∃ out events, Path c.cpu s events out ∧ ChildResult c.cpu s out site ∧ ChildTrace s site.operation events := by
  rcases site with ⟨dst, op⟩
  cases op with
  | multiply a b =>
    cases dst with
    | result _ => contradiction
    | scratch i =>
      obtain ⟨out, events, path, result, _, inv, initial, trace⟩ :=
        multiply_execution c placed ctx i a b here ready.first (ready.second b rfl)
      exact ⟨out, events, path, result, .multiply inv initial trace⟩
  | add a b =>
    have aliases : (∀ j, dst = .result j → ∃ i, a = .scratch i) ∧
        (∀ j, dst = .result j → ∃ i, b = .scratch i) := by
      cases dst with
      | scratch i => exact ⟨(by intro _ bad; cases bad), (by intro _ bad; cases bad)⟩
      | result _ => exact ⟨fun _ _ => scratch_operand supported.1, fun _ _ => scratch_operand supported.2⟩
    obtain ⟨path, result, boundary⟩ :=
      Add.execute c dst a b placed ctx here ready.first (ready.second b rfl) aliases.1 aliases.2
    exact ⟨_, _, path, result, .add boundary⟩
  | subtract a b =>
    have aliases : (∀ j, dst = .result j → ∃ i, a = .scratch i) ∧
        (∀ j, dst = .result j → ∃ i, b = .scratch i) := by
      cases dst with
      | scratch i => exact ⟨(by intro _ bad; cases bad), (by intro _ bad; cases bad)⟩
      | result _ => exact ⟨fun _ _ => scratch_operand supported.1, fun _ _ => scratch_operand supported.2⟩
    obtain ⟨path, result, boundary⟩ :=
      Sub.execute c dst a b placed ctx here ready.first (ready.second b rfl) aliases.1 aliases.2
    exact ⟨_, _, path, result, .subtract boundary⟩
  | rotate a =>
    cases dst with
    | result _ => contradiction
    | scratch i =>
      obtain ⟨path, result, boundary, run⟩ := Rotate.execution c i a here placed ctx ready.first
      exact ⟨_, _, path, result, .rotate boundary run⟩

theorem certified_stages : checkedStages [] true stages = true := by decide +kernel

theorem Context.after_call {base : Addr} (c : Invocation base) {s t : CPU} {events} {site : Site}
    (ctx : Context c.cpu s) (path : Path c.cpu s events t) (step : Step (layout c.cpu) site s.mem t.mem) :
    Context c.cpu t := by
  apply ctx.after_path c path
  intro p inPool
  apply step.frame p
  · exact fun h => c.stackPool p ⟨child_inside c p h, inPool⟩
  · intro h
    rcases site with ⟨d, op⟩
    cases d with
    | scratch j =>
      exact c.stackPool p ⟨work_inside c p (Crypto.BlsFp12Square.work_inside (valid_layout c) j p h), inPool⟩
    | result j =>
      exact c.resultPool p ⟨coefficient_inside c.resultValid j p h, inPool⟩

inductive StagesTrace (initial : CPU) :
    CPU → List (Site × Nat) → List (List Access) → Prop where
  | nil (s) : StagesTrace initial s [] []
  | cons {s next : CPU} {site : Site} {offset : Nat} {rest : List (Site × Nat)}
      {nested tail : List (List Access)}
      (pointers : Pointers initial s) (i : Nat) (pc : s.pc = initial.pc + BitVec.ofNat 64 i)
      (certificate : checkStages i ((site, offset) :: rest) = true)
      (call : Dispatch initial s (enterSite site offset s) site offset (observations (arguments site ++ [Crypto.BlsFp12Square.RISCV64.call site offset]) s))
      (child : ChildTrace (enterSite site offset s) site.operation nested)
      (more : StagesTrace initial next rest tail) :
      StagesTrace initial s ((site, offset) :: rest)
        (observations (arguments site ++ [Crypto.BlsFp12Square.RISCV64.call site offset]) s ++ (nested ++ tail))

structure StageResult (initial curr out : CPU) (sites : List (Site × Nat)) (events : List (List Access)) : Prop where
  path : Path initial curr events out
  trace : StagesTrace initial curr sites events
  flow : Flow (layout initial) (sites.map Prod.fst) curr.mem out.mem
  pointers : Pointers initial out
  cursor : out.pc = initial.pc + 154#64
  outside : ∀ p, ¬(layout initial).child.Contains p → ¬(workArea (layout initial)).Contains p →
    ¬(whole (layout initial).result).Contains p → out.mem.cells p = curr.mem.cells p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem run_stages {base : Addr} (c : Invocation base)
    (sites : List (Site × Nat)) (i : Nat) (curr : CPU) (written : List (Fin 3)) (inputLive : Bool)
    (loaded : Placed c.cpu curr) (ctx : Context c.cpu curr) (pointers : Pointers c.cpu curr)
    (pc : curr.pc = c.cpu.pc + BitVec.ofNat 64 i) (can : CanonicalMemory (layout c.cpu) curr.mem written inputLive)
    (aligned : alignSites sites = true) (init : checkedStages written inputLive sites = true)
    (certified : checkStages i sites = true) :
    ∃ out events, StageResult c.cpu curr out sites events := by
  induction sites generalizing i curr written inputLive with
  | nil =>
    have atTail : i = 154 := beq_iff_eq.mp certified
    exact ⟨curr, [], .nil curr, .nil _, .nil _, pointers, atTail ▸ pc, fun _ _ _ _ => rfl⟩
  | cons pair rest ih =>
    rcases pair with ⟨site, offset⟩
    have body := certified
    simp only [checkStages, Bool.and_eq_true, beq_iff_eq] at body
    simp only [alignSites, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at aligned
    simp only [checkedStages, Bool.and_eq_true, decide_eq_true_eq] at init
    have dispatched := dispatch c loaded pointers pc aligned.1 certified
    let child := enterSite site offset curr
    have innerCtx : Context c.cpu child :=
      ctx.after_path c dispatched.path (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) dispatched.sameMem)
    have ready : Ready (layout c.cpu) child.mem site.operation := by
      refine ⟨?_, ?_⟩
      · rw [dispatched.sameMem]
        exact can.ready _ init.1.1.2
      · intro b selected
        rw [dispatched.sameMem]
        apply can.ready
        simpa only [selected, Option.all_some] using init.1.2
    obtain ⟨after, childEvents, childPath, result, childTrace⟩ :=
      child_execution c site (dispatched.path.keeps_placed loaded) innerCtx dispatched.placed ready init.1.1.1
    have writtenHere : Step (layout c.cpu) site curr.mem after.mem := dispatched.sameMem ▸ result.value
    have afterPtrs : Pointers c.cpu after :=
      ⟨result.resultPointer.trans dispatched.pointer.result, result.leftPointer.trans dispatched.pointer.input, result.stack.trans dispatched.pointer.work⟩
    have afterPc : after.pc = c.cpu.pc + BitVec.ofNat 64 (offset + 4) := result.returns.trans dispatched.ret
    obtain ⟨out, events, tail⟩ := ih (offset+4) after (writtenAfter site written) (readsInputAfter site inputLive)
      (childPath.keeps_placed (dispatched.path.keeps_placed loaded))
      (innerCtx.after_call c childPath result.value) afterPtrs afterPc
      (can.advance (valid_layout c) writtenHere) aligned.2 init.2 body.2
    refine ⟨out, _, dispatched.path.append (childPath.append tail.path),
      .cons pointers i pc certified dispatched childTrace tail.trace, .step writtenHere tail.flow,
      tail.pointers, tail.cursor, ?_⟩
    intro p childAway workAway resultAway
    apply (tail.outside p childAway workAway resultAway).trans
    apply writtenHere.frame p childAway
    rcases site with ⟨dest, op⟩
    cases dest with
    | result j => exact fun h => resultAway (coefficient_inside c.resultValid j p h)
    | scratch j => exact fun h => workAway (Crypto.BlsFp12Square.work_inside (valid_layout c) j p h)

end Crypto.BlsFp12Square.RISCV64
