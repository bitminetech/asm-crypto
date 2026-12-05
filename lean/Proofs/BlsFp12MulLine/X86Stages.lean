import Proofs.BlsFp12MulLine.X86Context
import Proofs.BlsFp12MulLine.X86Multiply
import Proofs.BlsFp12MulLine.X86Rotate
import Proofs.BlsFp12MulLine.X86Add
import Proofs.BlsFp12MulLine.X86Sub
import Proofs.BlsFp12MulLine.X86Nonresidue

namespace Crypto.BlsFp12MulLine.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.BlsFp6Neg (readFp6 readFp2 fullRegion fp2_bytes_agree)
open Crypto.BlsFp6Mul.X86_64 (restrict)

inductive ChildTrace (s : Cpu) (a : Authority) : Site → List Event → Prop where
  | multiply {events p} {d : Destination} {l r : Operand}
      (inv : BlsFp2Mul.X86_64.Invocation p)
      (initial : inv.cpu = s) (bindings : inv.authority = restrict a (BlsFp2Mul.X86_64.parameters s))
      (observed : BlsFp2Mul.X86_64.CallObservation inv.cpu inv.authority events) :
      ChildTrace s a (.fp2 d (.multiply l r)) events
  | add {trace} {d : Destination} {l r : Operand}
      (boundary : BlsFp2Add.X86_64.Boundary s)
      (observed : BlsFp2Add.X86_64.Routes s a trace) : ChildTrace s a (.fp2 d (.add l r)) trace.events
  | subtract {trace} {d : Destination} {l r : Operand}
      (boundary : BlsFp2Sub.X86_64.Boundary s)
      (observed : BlsFp2Sub.X86_64.Routes s a trace) : ChildTrace s a (.fp2 d (.subtract l r)) trace.events
  | twist {trace} {d : Destination} {l : Operand}
      (boundary : BlsFp2MulNr.X86_64.Boundary s)
      (observed : BlsFp2MulNr.X86_64.Route s a trace) : ChildTrace s a (.fp2 d (.twist l)) trace.events
  | add6 {trace} {d l r : Fp6Slot} (boundary : BlsFp6Add.X86_64.Boundary s)
      (observed : BlsFp6Add.X86_64.Routes s a trace) : ChildTrace s a (.fp6 d (.add l r)) trace.events
  | subtract6 {trace} {d l r : Fp6Slot} (boundary : BlsFp6Sub.X86_64.Boundary s)
      (observed : BlsFp6Sub.X86_64.Routes s a trace) : ChildTrace s a (.fp6 d (.subtract l r)) trace.events
  | rotate6 {trace} {d l : Fp6Slot} (boundary : BlsFp6MulV.X86_64.Boundary s)
      (observed : BlsFp6MulV.X86_64.Route s a trace) : ChildTrace s a (.fp6 d (.rotate l)) (trace.events s)

private theorem three_canonical {l : Layout} (fit : l.Valid) (m : Arm64.Memory) (a : Fp6Slot)
    (read : ∀ i : Fin 3, (readFp2 m ((a.operand i).address l)).canonical) :
    (readFp6 m (a.address l)).canonical := by
  simp only [Fp6Slot.coefficient_address] at read
  exact ⟨read 0, read 1, read 2⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 5500000 in
theorem child_execution {base : Val} (c : Invocation base) {s : Cpu} (site : Site)
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s) (here : Located c.cpu s site)
    (ready : ∀ a ∈ site.reads, (readFp2 (byteView s.mem) (a.address (layout c.cpu))).canonical) :
    ∃ out events, Path c.cpu c.authority s events out ∧ ChildResult c.cpu s out site ∧
      ChildTrace s c.authority site events := by
  cases site with
  | fp2 d op =>
    cases op with
    | multiply a b =>
      obtain ⟨events, path, step, ret, sp, live, saved, p, inv, cpu, binds, trace⟩ :=
        multiply_execution c placed ctx d a b here (ready a (by simp [Site.reads])) (ready b (by simp [Site.reads]))
      exact ⟨_, events, path, ⟨step, ret, sp.trans (by rw [here.stack, BitVec.sub_add_cancel]), live, saved⟩,
        .multiply inv cpu binds trace⟩
    | add a b =>
      obtain ⟨trace, observed, path, step, ret, sp, live, saved, boundary⟩ :=
        Add.execute c placed ctx d a b here (ready a (by simp [Site.reads])) (ready b (by simp [Site.reads]))
      exact ⟨_, trace.events, path, ⟨step, ret, sp.trans (by rw [here.stack, BitVec.sub_add_cancel]), live, saved⟩,
        .add boundary observed⟩
    | subtract a b =>
      obtain ⟨trace, observed, path, step, ret, sp, live, saved, boundary⟩ :=
        Sub.execute c placed ctx d a b here (ready a (by simp [Site.reads])) (ready b (by simp [Site.reads]))
      exact ⟨_, trace.events, path, ⟨step, ret, sp.trans (by rw [here.stack, BitVec.sub_add_cancel]), live, saved⟩,
        .subtract boundary observed⟩
    | twist a =>
      obtain ⟨trace, observed, path, step, ret, sp, live, saved, boundary⟩ :=
        NR.execute c placed ctx d a here (ready a (by simp [Site.reads]))
      exact ⟨_, trace.events, path, ⟨step, ret, sp.trans (by rw [here.stack, BitVec.sub_add_cancel]), live, saved⟩,
        .twist boundary observed⟩
  | fp6 d op =>
    cases op with
    | add a b =>
      have ca := three_canonical (valid_layout c) (byteView s.mem) a (fun i => ready _ (by fin_cases i <;> simp [Site.reads]))
      have cb := three_canonical (valid_layout c) (byteView s.mem) b (fun i => ready _ (by fin_cases i <;> simp [Site.reads]))
      obtain ⟨trace, path, result, observed, boundary⟩ := Add6.execute c d a b placed ctx here ca cb
      exact ⟨_, trace.events, path, result, .add6 boundary observed⟩
    | subtract a b =>
      have ca := three_canonical (valid_layout c) (byteView s.mem) a (fun i => ready _ (by fin_cases i <;> simp [Site.reads]))
      have cb := three_canonical (valid_layout c) (byteView s.mem) b (fun i => ready _ (by fin_cases i <;> simp [Site.reads]))
      obtain ⟨trace, path, result, observed, boundary⟩ := Sub6.execute c d a b placed ctx here ca cb
      exact ⟨_, trace.events, path, result, .subtract6 boundary observed⟩
    | rotate a =>
      have ca := three_canonical (valid_layout c) (byteView s.mem) a (fun i => ready _ (by fin_cases i <;> simp [Site.reads]))
      obtain ⟨trace, observed, path, result, boundary⟩ := Rotate.execution c d a here placed ctx ca
      exact ⟨_, trace.events s, path, result, .rotate6 boundary observed⟩

theorem call_read {base : Val} (c : Invocation base) {s q t : Cpu} {site : Site} {offset : Nat} {events}
    (launch : Dispatched c.cpu s q t site offset c.authority events) (op : Operand) :
    readFp2 (byteView t.mem) (op.address (layout c.cpu)) =
      readFp2 (byteView s.mem) (op.address (layout c.cpu)) :=
  fp2_bytes_agree _ _ (op.valid (valid_layout c))
    (fun p h => call_outside c launch p (fun touch => op.child_apart (valid_layout c) p ⟨touch, h⟩))

theorem stages_initialized : checked [] (stages.map Prod.fst) = true :=
  (show stages.map Prod.fst = plan from rfl).symm ▸ checked_plan

inductive StagesTrace (initial : Cpu) (a : Authority) :
    Cpu → List (Site × Nat) → List Event → Prop where
  | nil (s) : StagesTrace initial a s [] []
  | cons {s args entered next : Cpu} {site : Site} {offset : Nat} {rest : List (Site × Nat)}
      {head nested tail : List Event}
      (pointers : Pointers initial s) (i : Nat) (pc : s.rip = initial.rip + BitVec.ofNat 64 i)
      (certificate : checkStages i ((site, offset) :: rest) = true)
      (call : Dispatched initial s args entered site offset a head)
      (routed : entered = callState site offset initial.rip args)
      (child : ChildTrace entered a site nested)
      (more : StagesTrace initial a next rest tail) :
      StagesTrace initial a s ((site, offset) :: rest) (head ++ (nested ++ tail))

structure StageResult (initial curr out : Cpu) (a : Authority) (sites : List (Site × Nat)) (events : List Event) : Prop where
  path : Path initial a curr events out
  trace : StagesTrace initial a curr sites events
  flow : Flow (layout initial) (sites.map Prod.fst) (byteView curr.mem) (byteView out.mem)
  pointers : Pointers initial out
  cursor : out.rip = initial.rip + 877#64
  live : out.ms = none
  outside : ∀ p, ¬(layout initial).child.Contains p → ¬(layout initial).workRegion.Contains p →
    ¬(layout initial).stateRegion.Contains p → (byteView out.mem).cells p = (byteView curr.mem).cells p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6800000 in
theorem run_stages {base : Val} (c : Invocation base)
    (sites : List (Site × Nat)) (i : Nat) (curr : Cpu) (written : List Operand)
    (loaded : Placed c.cpu curr c.authority) (ctx : Context c.cpu curr) (pointers : Pointers c.cpu curr)
    (live : curr.ms = none) (pc : curr.rip = c.cpu.rip + BitVec.ofNat 64 i)
    (can : Canonical (layout c.cpu) (byteView curr.mem) written)
    (bounds : siteBounds sites = true) (init : checked written (sites.map Prod.fst) = true)
    (certified : checkStages i sites = true) :
    ∃ out events, StageResult c.cpu curr out c.authority sites events := by
  induction sites generalizing i curr written with
  | nil =>
    have atTail : i = 877 := beq_iff_eq.mp certified
    exact ⟨curr, [], .nil curr, .nil _, .nil _, pointers, atTail ▸ pc, live, fun _ _ _ _ => rfl⟩
  | cons pair rest ih =>
    rcases pair with ⟨site, offset⟩
    have body := certified
    simp only [checkStages, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at body
    simp only [siteBounds, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at bounds
    simp only [List.map_cons, checked, Bool.and_eq_true] at init
    obtain ⟨head, dispatch⟩ := dispatch c loaded pointers live pc bounds.1 certified
    let args := callArguments site curr
    let child := callState site offset c.cpu.rip args
    have placed : Placed c.cpu child c.authority := loaded.of_cells c.codeValid (by
      intro image p hit
      exact call_outside c dispatch p (fun childHit => c.stackCode image p ⟨child_inside c p childHit, hit⟩))
    have context : Context c.cpu child := ctx.of_cells c (by
      intro p hit
      exact call_outside c dispatch p (fun childHit => c.stackPool p ⟨child_inside c p childHit, hit⟩))
    have ready : ∀ a ∈ site.reads, (readFp2 (byteView child.mem) (a.address (layout c.cpu))).canonical := by
      intro a member
      rw [call_read c dispatch]
      exact can a (List.all_eq_true.mp init.1 a member)
    obtain ⟨after, childEvents, childPath, result, childTrace⟩ :=
      child_execution c site placed context dispatch.entry ready
    have writtenHere : Step (layout c.cpu) site (byteView curr.mem) (byteView after.mem) := by
      refine ⟨?_, fun p away out => (result.value.frame p away out).trans (call_outside c dispatch p away)⟩
      have same (a : Operand) : read2 (layout c.cpu) (byteView child.mem) a =
          read2 (layout c.cpu) (byteView curr.mem) a := by unfold read2; rw [call_read c dispatch]
      have eq : slots (layout c.cpu) (byteView child.mem) = slots (layout c.cpu) (byteView curr.mem) := by
        unfold slots
        rw [show (fun i : Fin 6 => read2 (layout c.cpu) (byteView child.mem) (.writable (.accumulator i))) = _ from funext (fun i => same _)]
        rw [show (fun i : Fin 3 => read2 (layout c.cpu) (byteView child.mem) (.line i)) = _ from funext (fun i => same _)]
        rw [show (fun i : Fin 14 => some (read2 (layout c.cpu) (byteView child.mem) (temporary i))) = _ from funext (fun i => congrArg some (same _))]
      cases site with
      | fp2 d op =>
        have sound := result.value.sound
        unfold Site.Sound at sound ⊢
        rw [eq] at sound
        exact sound
      | fp6 d op =>
        have sound := result.value.sound
        unfold Site.Sound at sound ⊢
        rw [eq] at sound
        exact sound
    have childRegs (r : GPR) (notStack : r ≠ .rsp) : child.regs.get r = args.regs.get r := by
      unfold child callState
      exact Regs.get_set_ne _ _ _ _ (Ne.symm notStack)
    have afterPtrs : Pointers c.cpu after := by
      refine ⟨(result.pointers 0).trans ((childRegs .rbx (by decide)).trans dispatch.pointers.accumulator),
        (result.pointers 1).trans ((childRegs .rbp (by decide)).trans dispatch.pointers.line), ?_⟩
      rw [result.stack, dispatch.entry.stack, BitVec.sub_add_cancel]
    have afterPc : after.rip = c.cpu.rip + BitVec.ofNat 64 (offset + 5) := result.returns.trans dispatch.continuation
    obtain ⟨out, events, tail⟩ := ih (offset+5) after (site.writes ++ written)
      (placed.after_step c result.value) (context.after_step c result.value) afterPtrs result.live afterPc
      (writtenHere.canonical (valid_layout c) can) bounds.2 init.2 body.2
    refine ⟨out, head ++ (childEvents ++ events), dispatch.path.append (childPath.append tail.path),
      .cons pointers i pc certified dispatch rfl childTrace tail.trace, .cons writtenHere tail.flow,
      tail.pointers, tail.cursor, tail.live, ?_⟩
    intro p childAway workAway resultAway
    apply (tail.outside p childAway workAway resultAway).trans
    exact writtenHere.frame p childAway
      (fun hit => (site_output_cover c site p hit).elim workAway resultAway)

end Crypto.BlsFp12MulLine.X86_64
