import Proofs.BlsFp12CyclotomicSquare.X86Context
import Proofs.BlsFp12CyclotomicSquare.X86Multiply
import Proofs.BlsFp12CyclotomicSquare.X86Add
import Proofs.BlsFp12CyclotomicSquare.X86Sub
import Proofs.BlsFp12CyclotomicSquare.X86Nonresidue
import Proofs.BlsFp12CyclotomicSquare.ARMStages

namespace Crypto.BlsFp12CyclotomicSquare.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.BlsFp6Neg (readFp6 readFp2 fullRegion fp2_bytes_agree)
open Crypto.BlsFp6Mul.X86_64 (restrict)
open Crypto.BlsFp12CyclotomicSquare.ARM64 (Step Realizes memoryValues operation_evaluated)

inductive ChildTrace (s : Cpu) (a : Authority) : Site → List Event → Prop where
  | multiply {events p} {d : Destination} {l r : Operand}
      (inv : BlsFp2Mul.X86_64.Invocation p)
      (initial : inv.cpu = s) (bindings : inv.authority = restrict a (BlsFp2Mul.X86_64.parameters s))
      (observed : BlsFp2Mul.X86_64.CallObservation inv.cpu inv.authority events) :
      ChildTrace s a ⟨d, .multiply l r⟩ events
  | add {trace} {d : Destination} {l r : Operand}
      (boundary : BlsFp2Add.X86_64.Boundary s)
      (observed : BlsFp2Add.X86_64.Routes s a trace) : ChildTrace s a ⟨d, .add l r⟩ trace.events
  | subtract {trace} {d : Destination} {l r : Operand}
      (boundary : BlsFp2Sub.X86_64.Boundary s)
      (observed : BlsFp2Sub.X86_64.Routes s a trace) : ChildTrace s a ⟨d, .subtract l r⟩ trace.events
  | twist {trace} {d : Destination} {l : Operand}
      (boundary : BlsFp2MulNr.X86_64.Boundary s)
      (observed : BlsFp2MulNr.X86_64.Route s a trace) : ChildTrace s a ⟨d, .nonresidue l⟩ trace.events
set_option maxRecDepth 22000 in
set_option maxHeartbeats 5500000 in
theorem child_execution {base : Val} (c : Invocation base) {s : Cpu} (site : Site)
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s) (here : Located c.cpu s site)
    (ready : (readFp2 (byteView s.mem) (site.operation.first.address (layout c.cpu))).canonical ∧
      ∀ b, site.operation.second = some b → (readFp2 (byteView s.mem) (b.address (layout c.cpu))).canonical) :
    ∃ out events, Path c.cpu c.authority s events out ∧ ChildResult c.cpu s out site ∧
      ChildTrace s c.authority site events := by
  rcases site with ⟨d, op⟩
  cases op with
  | multiply a b =>
    obtain ⟨events, path, step, ret, sp, live, saved, p, inv, cpu, binds, trace⟩ :=
      multiply_execution c placed ctx d a b here ready.1 (ready.2 b rfl)
    exact ⟨_, events, path, ⟨step, ret, sp.trans (by rw [here.stack, BitVec.sub_add_cancel]), live, saved⟩,
      .multiply inv cpu binds trace⟩
  | add a b =>
    obtain ⟨trace, observed, path, step, ret, sp, live, saved, boundary⟩ :=
      Add.execute c placed ctx d a b here ready.1 (ready.2 b rfl)
    exact ⟨_, trace.events, path, ⟨step, ret, sp.trans (by rw [here.stack, BitVec.sub_add_cancel]), live, saved⟩,
      .add boundary observed⟩
  | subtract a b =>
    obtain ⟨trace, observed, path, step, ret, sp, live, saved, boundary⟩ :=
      Sub.execute c placed ctx d a b here ready.1 (ready.2 b rfl)
    exact ⟨_, trace.events, path, ⟨step, ret, sp.trans (by rw [here.stack, BitVec.sub_add_cancel]), live, saved⟩,
      .subtract boundary observed⟩
  | nonresidue a =>
    obtain ⟨trace, observed, path, step, ret, sp, live, saved, boundary⟩ :=
      NR.execute c placed ctx d a here ready.1
    exact ⟨_, trace.events, path, ⟨step, ret, sp.trans (by rw [here.stack, BitVec.sub_add_cancel]), live, saved⟩,
      .twist boundary observed⟩

theorem call_read {base : Val} (c : Invocation base) {s q t : Cpu} {site : Site} {offset : Nat} {events}
    (launch : Dispatched c.cpu s q t site offset c.authority events) (op : Operand) :
    readFp2 (byteView t.mem) (op.address (layout c.cpu)) =
      readFp2 (byteView s.mem) (op.address (layout c.cpu)) :=
  fp2_bytes_agree _ _ (op.valid (valid_layout c))
    (fun p h => call_outside c launch p (fun touch => op.apart_child (valid_layout c) p ⟨touch, h⟩))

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

structure StageResult (initial curr out : Cpu) (a : Authority) (sites : List (Site × Nat)) (finalValues : Values) (events : List Event) : Prop where
  path : Path initial a curr events out
  trace : StagesTrace initial a curr sites events
  values : Realizes (layout initial) (byteView out.mem) finalValues
  pointers : Pointers initial out
  cursor : out.rip = initial.rip + 1204#64
  live : out.ms = none
  outside : ∀ p, ¬(layout initial).child.Contains p → ¬(layout initial).workRegion.Contains p →
    ¬(layout initial).resultRegion.Contains p → (byteView out.mem).cells p = (byteView curr.mem).cells p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6800000 in
theorem run_stages {base : Val} (c : Invocation base)
    (sites : List (Site × Nat)) (i : Nat) (curr : Cpu) (v final : Values)
    (loaded : Placed c.cpu curr c.authority) (ctx : Context c.cpu curr) (pointers : Pointers c.cpu curr)
    (live : curr.ms = none) (pc : curr.rip = c.cpu.rip + BitVec.ofNat 64 i)
    (realizes : Realizes (layout c.cpu) (byteView curr.mem) v)
    (bounds : siteBounds sites = true) (arithmetic : runPlan v (sites.map Prod.fst) = some final)
    (certified : checkStages i sites = true) :
    ∃ out events, StageResult c.cpu curr out c.authority sites final events := by
  induction sites generalizing i curr v with
  | nil =>
    have atTail : i = 1204 := beq_iff_eq.mp certified
    have solved : v = final := Option.some.inj arithmetic
    exact ⟨curr, [], .nil curr, .nil _, solved ▸ realizes, pointers, atTail ▸ pc, live, fun _ _ _ _ => rfl⟩
  | cons pair rest ih =>
    rcases pair with ⟨site, offset⟩
    have body := certified
    simp only [checkStages, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at body
    simp only [siteBounds, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at bounds
    obtain ⟨head, dispatch⟩ := dispatch c loaded pointers live pc bounds.1 certified
    let args := callArguments site curr
    let child := callState site offset c.cpu.rip args
    have placed : Placed c.cpu child c.authority := loaded.of_cells c.codeValid (by
      intro image p hit
      exact call_outside c dispatch p (fun childHit => c.stackCode image p ⟨child_inside c p childHit, hit⟩))
    have context : Context c.cpu child := ctx.of_cells c (by
      intro p hit
      exact call_outside c dispatch p (fun childHit => c.stackPool p ⟨child_inside c p childHit, hit⟩))
    cases found : site.operation.evaluate v with
    | none =>
      simp only [List.map_cons, runPlan, found] at arithmetic
      cases arithmetic
    | some value =>
      have evaluated := operation_evaluated found
      obtain ⟨fst, hf⟩ := evaluated.first
      have ready : (readFp2 (byteView child.mem) (site.operation.first.address (layout c.cpu))).canonical ∧
          ∀ b, site.operation.second = some b → (readFp2 (byteView child.mem) (b.address (layout c.cpu))).canonical := by
        constructor
        · rw [call_read c dispatch]
          exact realizes.readable hf
        · intro b hb
          obtain ⟨snd, hs⟩ := evaluated.second b hb
          rw [call_read c dispatch]
          exact realizes.readable hs
      obtain ⟨after, childEvents, childPath, result, childTrace⟩ :=
        child_execution c site placed context dispatch.entry ready
      have decoded (a : Operand) (z : EthLib.Cryptography.Bls.Fp2) (hr : v.read a = some z) :
          (memoryValues (layout c.cpu) (byteView child.mem)).read a = some z := by
        have h := realizes.decode_read hr
        cases a with
        | input i =>
          change some (ARM64.decode2 (readFp2 (byteView child.mem) ((Operand.input i).address (layout c.cpu)))) = _
          rw [call_read c dispatch]
          exact h
        | scratch i =>
          change some (ARM64.decode2 (readFp2 (byteView child.mem) ((Operand.scratch i).address (layout c.cpu)))) = _
          rw [call_read c dispatch]
          exact h
      have numeric := evaluated.agrees _ decoded
      obtain ⟨w, proof, stored⟩ := result.value.sound
      have eq : w = value := Option.some.inj (proof.symm.trans numeric)
      have writtenHere : Step (layout c.cpu) site (byteView curr.mem) (byteView after.mem) := by
        refine ⟨⟨value, evaluated.agrees _ (fun _ _ => realizes.decode_read), ?_⟩,
          fun p away out => (result.value.frame p away out).trans (call_outside c dispatch p away)⟩
        rwa [eq] at stored
      have nextVal := realizes.store (valid_layout c) writtenHere value (by rwa [eq] at stored)
      have nextArith : runPlan (v.store value site.destination) (List.map Prod.fst rest) = some final := by
        simpa only [List.map_cons, runPlan, found, Option.bind_some] using arithmetic
      have childRegs (r : GPR) (notStack : r ≠ .rsp) : child.regs.get r = args.regs.get r := by
        unfold child callState
        exact Regs.get_set_ne _ _ _ _ (Ne.symm notStack)
      have afterPtrs : Pointers c.cpu after := by
        refine ⟨(result.pointers 0).trans ((childRegs .rbx (by decide)).trans dispatch.pointers.result),
          (result.pointers 1).trans ((childRegs .rbp (by decide)).trans dispatch.pointers.input), ?_⟩
        rw [result.stack, dispatch.entry.stack, BitVec.sub_add_cancel]
      have afterPc : after.rip = c.cpu.rip + BitVec.ofNat 64 (offset + 5) := result.returns.trans dispatch.continuation
      obtain ⟨out, events, tail⟩ := ih (offset+5) after (v.store value site.destination)
        (placed.after_step c result.value) (context.after_step c result.value) afterPtrs result.live afterPc
        nextVal bounds.2 nextArith body.2
      refine ⟨out, head ++ (childEvents ++ events), dispatch.path.append (childPath.append tail.path),
        .cons pointers i pc certified dispatch rfl childTrace tail.trace, tail.values,
        tail.pointers, tail.cursor, tail.live, ?_⟩
      intro p childAway workAway resultAway
      apply (tail.outside p childAway workAway resultAway).trans
      exact writtenHere.frame p childAway
        (fun hit => (site_output_cover c site p hit).elim workAway resultAway)

end Crypto.BlsFp12CyclotomicSquare.X86_64
