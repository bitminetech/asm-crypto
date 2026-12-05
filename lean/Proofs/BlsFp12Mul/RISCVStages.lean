import Proofs.BlsFp12Mul.RISCVRotate
import Proofs.BlsFp12Mul.Flow

namespace Crypto.BlsFp12Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.BlsFp6Neg (readFp6 fullRegion)

def IsScratch : Operand → Prop
  | .scratch _ => True
  | _ => False

instance (a : Operand) : Decidable (IsScratch a) := by
  cases a <;> unfold IsScratch <;> infer_instance

theorem scratch_operand {a : Operand} (h : IsScratch a) : ∃ i, a = .scratch i := by
  cases a <;> first | exact False.elim h | exact ⟨_, rfl⟩

def supportedSite : Site → Prop
  | ⟨.scratch _, _⟩ => True
  | ⟨.low, .add a b⟩ => IsScratch a ∧ IsScratch b
  | ⟨.low, _⟩ => False

instance (s : Site) : Decidable (supportedSite s) := by
  rcases s with ⟨d, op⟩
  cases d <;> cases op <;> unfold supportedSite <;> infer_instance


structure Ready (l : Layout) (m : Arm64.Memory) (op : Operation) : Prop where
  first : (readFp6 m ((Operation.firstArg op).address l)).canonical
  second : ∀ b, Operation.secondArg op = some b → (readFp6 m (b.address l)).canonical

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
    | low => contradiction
    | scratch i =>
      obtain ⟨out, events, path, result, _, inv, initial, trace⟩ :=
        multiply_execution c placed ctx i a b here ready.first (ready.second b rfl)
      exact ⟨out, events, path, result, .multiply inv initial trace⟩
  | add a b =>
    have aliases : (dst = .low → ∃ i, a = .scratch i) ∧
        (dst = .low → ∃ i, b = .scratch i) := by
      cases dst with
      | scratch i => exact ⟨(by intro bad; cases bad), (by intro bad; cases bad)⟩
      | low => exact ⟨fun _ => scratch_operand supported.1, fun _ => scratch_operand supported.2⟩
    obtain ⟨path, result, boundary⟩ :=
      Add.execute c dst a b placed ctx here ready.first (ready.second b rfl) aliases.1 aliases.2
    exact ⟨_, _, path, result, .add boundary⟩
  | subtract a b =>
    cases dst with
    | low => contradiction
    | scratch i =>
      obtain ⟨path, result, boundary⟩ :=
        Sub.execute c (.scratch i) a b placed ctx here ready.first (ready.second b rfl)
          (by intro bad; cases bad) (by intro bad; cases bad)
      exact ⟨_, _, path, result, .subtract boundary⟩
  | rotate a =>
    cases dst with
    | low => contradiction
    | scratch i =>
      obtain ⟨path, result, boundary, run⟩ := Rotate.execution c i a here placed ctx ready.first
      exact ⟨_, _, path, result, .rotate boundary run⟩

def writtenAfter (site : Site) (written : List (Fin 4)) : List (Fin 4) :=
  match site.output with
  | .scratch i => i :: written
  | .low => written

def checkedStages (written : List (Fin 4)) : List (Site × Nat) → Bool
  | [] => true
  | (site, _) :: tail =>
    decide (supportedSite site) &&
      ((Operation.firstArg site.operation).ready written) &&
      (Operation.secondArg site.operation).all (fun b => b.ready written) &&
      (match site.output with
        | .scratch _ => checkedStages (writtenAfter site written) tail
        | .low => tail.isEmpty)

theorem certified_stages : checkedStages [] stages = true := by decide +kernel

structure CanonicalMemory (l : Layout) (m : Arm64.Memory) (written : List (Fin 4)) : Prop where
  left : ∀ i, (readFp6 m (coefficientAt l.left i)).canonical
  right : ∀ i, (readFp6 m (coefficientAt l.right i)).canonical
  scratch : ∀ i ∈ written, (readFp6 m (workAt l i)).canonical

theorem CanonicalMemory.ready {l m written} (h : CanonicalMemory l m written) (a : Operand)
    (initialized : a.ready written = true) : (readFp6 m (a.address l)).canonical := by
  cases a with
  | left i => exact h.left i
  | right i => exact h.right i
  | scratch i => exact h.scratch i (List.contains_iff_mem.mp initialized)

theorem CanonicalMemory.advance {l m n written op i} (h : CanonicalMemory l m written) (v : l.Valid)
    (step : Step l ⟨.scratch i, op⟩ m n) : CanonicalMemory l n (i :: written) := by
  refine ⟨fun j => (step.scratch_left v j).symm ▸ h.left j,
    fun j => (step.scratch_right v j).symm ▸ h.right j, ?_⟩
  intro j ready
  by_cases same : i = j
  · subst j
    exact validated_output _ _ step.value
  · rw [step.scratch_kept v same]
    exact h.scratch j ((List.mem_cons.mp ready).resolve_left (Ne.symm same))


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
      exact c.stackPool p ⟨work_inside c p (Crypto.BlsFp12Mul.work_inside (valid_layout c) j p h), inPool⟩
    | low =>
      exact c.resultPool p ⟨coefficient_inside c.resultValid 0 p (by simpa [Output.address, coefficientAt] using h), inPool⟩

inductive StagesTrace (initial : CPU) :
    CPU → List (Site × Nat) → List (List Access) → Prop where
  | nil (s) : StagesTrace initial s [] []
  | cons {s next : CPU} {site : Site} {offset : Nat} {rest : List (Site × Nat)}
      {nested tail : List (List Access)}
      (pointers : Pointers initial s) (i : Nat) (pc : s.pc = initial.pc + BitVec.ofNat 64 i)
      (certificate : checkStages i ((site, offset) :: rest) = true)
      (call : Dispatch initial s (enterSite site offset s) site offset (observations (arguments site ++ [Crypto.BlsFp12Mul.RISCV64.call site offset]) s))
      (child : ChildTrace (enterSite site offset s) site.operation nested)
      (more : StagesTrace initial next rest tail) :
      StagesTrace initial s ((site, offset) :: rest)
        (observations (arguments site ++ [Crypto.BlsFp12Mul.RISCV64.call site offset]) s ++ (nested ++ tail))

structure StageResult (initial curr out : CPU) (sites : List (Site × Nat)) (events : List (List Access)) : Prop where
  path : Path initial curr events out
  trace : StagesTrace initial curr sites events
  flow : Flow (layout initial) (sites.map Prod.fst) curr.mem out.mem
  pointers : Pointers initial out
  cursor : out.pc = initial.pc + 158#64
  outside : ∀ p, ¬(layout initial).child.Contains p → ¬(workArea (layout initial)).Contains p →
    ¬(fullRegion (layout initial).result).Contains p → out.mem.cells p = curr.mem.cells p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem run_stages {base : Addr} (c : Invocation base)
    (sites : List (Site × Nat)) (i : Nat) (curr : CPU) (written : List (Fin 4))
    (loaded : Placed c.cpu curr) (ctx : Context c.cpu curr) (pointers : Pointers c.cpu curr)
    (pc : curr.pc = c.cpu.pc + BitVec.ofNat 64 i) (can : CanonicalMemory (layout c.cpu) curr.mem written)
    (aligned : alignSites sites = true) (init : checkedStages written sites = true)
    (certified : checkStages i sites = true) :
    ∃ out events, StageResult c.cpu curr out sites events := by
  induction sites generalizing i curr written with
  | nil =>
    have atTail : i = 158 := beq_iff_eq.mp certified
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
      ⟨result.resultPointer.trans dispatched.pointer.result, result.leftPointer.trans dispatched.pointer.left,
        result.rightPointer.trans dispatched.pointer.right, result.stack.trans dispatched.pointer.work⟩
    have afterPc : after.pc = c.cpu.pc + BitVec.ofNat 64 (offset + 4) := result.returns.trans dispatched.ret
    obtain ⟨out, events, tail⟩ : ∃ out events, StageResult c.cpu after out rest events := by
      rcases site with ⟨output, op⟩
      cases output with
      | scratch j =>
        exact ih (offset+4) after (j :: written) (childPath.keeps_placed (dispatched.path.keeps_placed loaded))
          (innerCtx.after_call c childPath result.value) afterPtrs afterPc
          (can.advance (valid_layout c) writtenHere) aligned.2 init.2 body.2
      | low =>
        have restEmpty : rest = [] := List.isEmpty_iff.mp init.2
        subst rest
        have atTail : offset + 4 = 158 := beq_iff_eq.mp body.2
        exact ⟨after, [], .nil after, .nil _, .nil _, afterPtrs, atTail ▸ afterPc, fun _ _ _ _ => rfl⟩
    refine ⟨out, _, dispatched.path.append (childPath.append tail.path),
      .cons pointers i pc certified dispatched childTrace tail.trace, .step writtenHere tail.flow,
      tail.pointers, tail.cursor, ?_⟩
    intro p childAway workAway resultAway
    apply (tail.outside p childAway workAway resultAway).trans
    apply writtenHere.frame p childAway
    rcases site with ⟨dest, op⟩
    cases dest with
    | low => exact resultAway
    | scratch j => exact fun h => workAway (Crypto.BlsFp12Mul.work_inside (valid_layout c) j p h)

end Crypto.BlsFp12Mul.RISCV64
