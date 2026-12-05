import Proofs.BlsFp12Square.X86Context
import Proofs.BlsFp12Square.X86Multiply
import Proofs.BlsFp12Square.X86Rotate
import Proofs.BlsFp12Square.Ready

namespace Crypto.BlsFp12Square.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp12Mul (whole coefficientAt coefficient_inside validated_output fp6_bytes_agree)
open Crypto.X86_64 (byteView Event)
open Crypto.BlsFp6Neg (readFp6 fullRegion)
open Crypto.BlsFp6Mul.X86_64 (restrict)

inductive ChildTrace (s : Cpu) (a : Authority) : Operation → List Event → Prop where
  | multiply {events out p} {l r : Operand}
      (inv : BlsFp6Mul.X86_64.Invocation p)
      (initial : inv.cpu = s) (bindings : inv.authority = restrict a (BlsFp6Mul.X86_64.parameters s))
      (observed : BlsFp6Mul.X86_64.Transcript inv.cpu out inv.authority events) :
      ChildTrace s a (.multiply l r) events
  | add {trace} {l r : Operand} (boundary : BlsFp6Add.X86_64.Boundary s)
      (observed : BlsFp6Add.X86_64.Routes s a trace) : ChildTrace s a (.add l r) trace.events
  | subtract {trace} {l r : Operand} (boundary : BlsFp6Sub.X86_64.Boundary s)
      (observed : BlsFp6Sub.X86_64.Routes s a trace) : ChildTrace s a (.subtract l r) trace.events
  | rotate {trace} {l : Operand} (boundary : BlsFp6MulV.X86_64.Boundary s)
      (observed : BlsFp6MulV.X86_64.Route s a trace) : ChildTrace s a (.rotate l) (trace.events s)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
theorem child_execution {base : Val} (c : Invocation base) {s : Cpu} (site : Site)
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s) (here : Located c.cpu s site)
    (ready : Ready (layout c.cpu) (byteView s.mem) site.operation) (supported : supportedSite site) :
    ∃ out events, Path c.cpu c.authority s events out ∧ ChildResult c.cpu s out site ∧
      ChildTrace s c.authority site.operation events := by
  rcases site with ⟨dst, op⟩
  cases op with
  | multiply a b =>
    cases dst with
    | result _ => contradiction
    | scratch i =>
      obtain ⟨out, events, path, result, _, inv, initial, binds, trace⟩ :=
        multiply_execution c placed ctx i a b here ready.first (ready.second b rfl)
      exact ⟨out, events, path, result, .multiply inv initial binds trace⟩
  | add a b =>
    have aliases : (∀ j, dst = .result j → ∃ i, a = .scratch i) ∧
        (∀ j, dst = .result j → ∃ i, b = .scratch i) := by
      cases dst with
      | scratch i => exact ⟨(by intro _ bad; cases bad), (by intro _ bad; cases bad)⟩
      | result _ => exact ⟨fun _ _ => scratch_operand supported.1, fun _ _ => scratch_operand supported.2⟩
    obtain ⟨trace, path, result, observed, boundary⟩ :=
      Add.execute c dst a b placed ctx here ready.first (ready.second b rfl) aliases.1 aliases.2
    exact ⟨_, trace.events, path, result, .add boundary observed⟩
  | subtract a b =>
    have aliases : (∀ j, dst = .result j → ∃ i, a = .scratch i) ∧
        (∀ j, dst = .result j → ∃ i, b = .scratch i) := by
      cases dst with
      | scratch i => exact ⟨(by intro _ bad; cases bad), (by intro _ bad; cases bad)⟩
      | result _ => exact ⟨fun _ _ => scratch_operand supported.1, fun _ _ => scratch_operand supported.2⟩
    obtain ⟨trace, path, result, observed, boundary⟩ :=
      Sub.execute c dst a b placed ctx here ready.first (ready.second b rfl) aliases.1 aliases.2
    exact ⟨_, trace.events, path, result, .subtract boundary observed⟩
  | rotate a =>
    cases dst with
    | result _ => contradiction
    | scratch i =>
      obtain ⟨trace, observed, path, result, boundary⟩ := Rotate.execution c i a here placed ctx ready.first
      exact ⟨_, trace.events s, path, result, .rotate boundary observed⟩

theorem certified_stages : checkedStages [] true stages = true := by decide +kernel

theorem call_read {base : Val} (c : Invocation base) {s q t : Cpu} {site : Site} {offset : Nat} {events}
    (launch : Dispatched c.cpu s q t site offset c.authority events) (op : Operand) :
    readFp6 (byteView t.mem) (op.address (layout c.cpu)) =
      readFp6 (byteView s.mem) (op.address (layout c.cpu)) :=
  fp6_bytes_agree _ _ (operand_valid (valid_layout c) op)
    (fun p h => call_outside c launch p (fun touch => child_operand c op p ⟨touch, h⟩))

inductive StagesTrace (initial : Cpu) (a : Authority) :
    Cpu → List (Site × Nat) → List Event → Prop where
  | nil (s) : StagesTrace initial a s [] []
  | cons {s args entered next : Cpu} {site : Site} {offset : Nat} {rest : List (Site × Nat)}
      {head nested tail : List Event}
      (pointers : Pointers initial s) (i : Nat) (pc : s.rip = initial.rip + BitVec.ofNat 64 i)
      (certificate : checkStages i ((site, offset) :: rest) = true)
      (call : Dispatched initial s args entered site offset a head)
      (routed : entered = callState site offset initial.rip args)
      (child : ChildTrace entered a site.operation nested)
      (more : StagesTrace initial a next rest tail) :
      StagesTrace initial a s ((site, offset) :: rest) (head ++ (nested ++ tail))

structure StageResult (initial curr out : Cpu) (a : Authority) (sites : List (Site × Nat)) (events : List Event) : Prop where
  path : Path initial a curr events out
  trace : StagesTrace initial a curr sites events
  flow : Flow (layout initial) (sites.map Prod.fst) (byteView curr.mem) (byteView out.mem)
  pointers : Pointers initial out
  cursor : out.rip = initial.rip + 227#64
  live : out.ms = none
  outside : ∀ p, ¬(layout initial).child.Contains p → ¬(workArea (layout initial)).Contains p →
    ¬(whole (layout initial).result).Contains p → (byteView out.mem).cells p = (byteView curr.mem).cells p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6800000 in
theorem run_stages {base : Val} (c : Invocation base)
    (sites : List (Site × Nat)) (i : Nat) (curr : Cpu) (written : List (Fin 3)) (inputLive : Bool)
    (loaded : Placed c.cpu curr c.authority) (ctx : Context c.cpu curr) (pointers : Pointers c.cpu curr)
    (live : curr.ms = none) (pc : curr.rip = c.cpu.rip + BitVec.ofNat 64 i)
    (can : CanonicalMemory (layout c.cpu) (byteView curr.mem) written inputLive)
    (bounds : siteBounds sites = true) (init : checkedStages written inputLive sites = true)
    (certified : checkStages i sites = true) :
    ∃ out events, StageResult c.cpu curr out c.authority sites events := by
  induction sites generalizing i curr written inputLive with
  | nil =>
    have atTail : i = 227 := beq_iff_eq.mp certified
    exact ⟨curr, [], .nil curr, .nil _, .nil _, pointers, atTail ▸ pc, live, fun _ _ _ _ => rfl⟩
  | cons pair rest ih =>
    rcases pair with ⟨site, offset⟩
    have body := certified
    simp only [checkStages, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at body
    simp only [siteBounds, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at bounds
    simp only [checkedStages, Bool.and_eq_true, decide_eq_true_eq] at init
    obtain ⟨head, dispatch⟩ := dispatch c loaded pointers live pc bounds.1 certified
    let args := callArguments site curr
    let child := callState site offset c.cpu.rip args
    have placed : Placed c.cpu child c.authority := loaded.of_cells c.codeValid (by
      intro image p hit
      exact call_outside c dispatch p (fun childHit => c.stackCode image p ⟨child_inside c p childHit, hit⟩))
    have context : Context c.cpu child := ctx.of_cells c (by
      intro p hit
      exact call_outside c dispatch p (fun childHit => c.stackPool p ⟨child_inside c p childHit, hit⟩))
    have ready : Ready (layout c.cpu) (byteView child.mem) site.operation := by
      refine ⟨?_, ?_⟩
      · rw [call_read c dispatch]
        exact can.ready _ init.1.1.2
      · intro b selected
        rw [call_read c dispatch]
        apply can.ready
        simpa only [selected, Option.all_some] using init.1.2
    obtain ⟨after, childEvents, childPath, result, childTrace⟩ :=
      child_execution c site placed context dispatch.entry ready init.1.1.1
    have writtenHere : Step (layout c.cpu) site (byteView curr.mem) (byteView after.mem) := by
      refine ⟨?_, fun p away out => (result.value.frame p away out).trans (call_outside c dispatch p away)⟩
      have same (a : Operand) : read (layout c.cpu) (byteView child.mem) a =
          read (layout c.cpu) (byteView curr.mem) a := by unfold read; rw [call_read c dispatch]
      have eq : read (layout c.cpu) (byteView child.mem) = read (layout c.cpu) (byteView curr.mem) :=
        funext same
      rw [← eq]
      exact result.value.value
    have childRegs (r : GPR) (notStack : r ≠ .rsp) : child.regs.get r = args.regs.get r := by
      unfold child callState
      exact Regs.get_set_ne _ _ _ _ (Ne.symm notStack)
    have afterPtrs : Pointers c.cpu after := by
      refine ⟨(result.pointers 0).trans ((childRegs .rbx (by decide)).trans dispatch.pointers.output),
        (result.pointers 1).trans ((childRegs .rbp (by decide)).trans dispatch.pointers.input), ?_⟩
      rw [result.stack, dispatch.entry.stack, BitVec.sub_add_cancel]
    have afterPc : after.rip = c.cpu.rip + BitVec.ofNat 64 (offset + 5) := result.returns.trans dispatch.continuation
    obtain ⟨out, events, tail⟩ := ih (offset+5) after (writtenAfter site written) (readsInputAfter site inputLive)
      (placed.after_step c result.value) (context.after_step c result.value) afterPtrs result.live afterPc
      (can.advance (valid_layout c) writtenHere) bounds.2 init.2 body.2
    refine ⟨out, head ++ (childEvents ++ events), dispatch.path.append (childPath.append tail.path),
      .cons pointers i pc certified dispatch rfl childTrace tail.trace, .step writtenHere tail.flow,
      tail.pointers, tail.cursor, tail.live, ?_⟩
    intro p childAway workAway resultAway
    apply (tail.outside p childAway workAway resultAway).trans
    apply writtenHere.frame p childAway
    rcases site with ⟨dest, op⟩
    cases dest with
    | result j => exact fun h => resultAway (coefficient_inside c.outputValid j p h)
    | scratch j => exact fun h => workAway (Crypto.BlsFp12Square.work_inside (valid_layout c) j p h)

end Crypto.BlsFp12Square.X86_64
