import Proofs.BlsFp12CyclotomicSquare.RISCVAdd
import Proofs.BlsFp12CyclotomicSquare.RISCVSub
import Proofs.BlsFp12CyclotomicSquare.RISCVNonresidue
import Proofs.BlsFp12CyclotomicSquare.ARMStages

namespace Crypto.BlsFp12CyclotomicSquare.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.BlsFp6Neg (readFp6 readFp2 fullRegion coefficientRegion)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.BlsFp12CyclotomicSquare.ARM64 (Step Realizes operation_evaluated memoryValues)

inductive ChildTrace (start s : CPU) : Site → List (List Access) → Prop where
  | multiply {d : Destination} {a b : Operand} {p : Addr}
      (inv : BlsFp2Mul.RISCV64.Invocation p) (initial : inv.cpu = view (BlsFp2Mul.RISCV64.parameters s) s) :
      ChildTrace start s ⟨d, .multiply a b⟩ (BlsFp2Mul.RISCV64.trace inv.cpu)
  | add {d : Destination} {a b : Operand}
      (boundary : BlsFp2Add.RISCV64.Boundary (view (childScope start ⟨d, .add a b⟩) s)) :
      ChildTrace start s ⟨d, .add a b⟩
        (BlsFp2Add.RISCV64.observation (view (childScope start ⟨d, .add a b⟩) s))
  | subtract {d : Destination} {a b : Operand}
      (boundary : BlsFp2Sub.RISCV64.Boundary (view (childScope start ⟨d, .subtract a b⟩) s)) :
      ChildTrace start s ⟨d, .subtract a b⟩
        (BlsFp2Sub.RISCV64.observation (view (childScope start ⟨d, .subtract a b⟩) s))
  | twist {d : Destination} {a : Operand}
      (boundary : BlsFp2MulNr.RISCV64.Boundary (view (childScope start ⟨d, .nonresidue a⟩) s)) :
      ChildTrace start s ⟨d, .nonresidue a⟩
        (BlsFp2MulNr.RISCV64.observation (view (childScope start ⟨d, .nonresidue a⟩) s))
set_option maxRecDepth 19000 in
set_option maxHeartbeats 5500000 in
theorem child_execution {base : Addr} (c : Invocation base) {s : CPU} (site : Site)
    (placed : Placed c.cpu s) (ctx : Context c.cpu s) (here : Located c.cpu s site)
    (ready : (readFp2 s.mem (site.operation.first.address (layout c.cpu))).canonical ∧
      ∀ b, site.operation.second = some b → (readFp2 s.mem (b.address (layout c.cpu))).canonical) :
    ∃ out events, Path c.cpu s events out ∧ ChildResult c.cpu s out site ∧ ChildTrace c.cpu s site events := by
  rcases site with ⟨d, op⟩
  cases op with
  | multiply a b =>
    obtain ⟨out, events, path, step, ret, sp, saved, platform, p, inv, cpu, seen⟩ :=
      multiply_execution c placed ctx d a b here ready.1 (ready.2 b rfl)
    subst events
    exact ⟨out, _, path, ⟨step, ret, sp.trans here.stack.symm, saved 2, saved 3, saved 4, platform.1, platform.2⟩, .multiply inv cpu⟩
  | add a b =>
    obtain ⟨out, path, step, ret, sp, saved, platform, boundary⟩ :=
      Add.execute c placed ctx d a b here ready.1 (ready.2 b rfl)
    exact ⟨out, _, path, ⟨step, ret, sp.trans here.stack.symm, saved 2, saved 3, saved 4, platform.1, platform.2⟩, .add boundary⟩
  | subtract a b =>
    obtain ⟨out, path, step, ret, sp, saved, platform, boundary⟩ :=
      Sub.execute c placed ctx d a b here ready.1 (ready.2 b rfl)
    exact ⟨out, _, path, ⟨step, ret, sp.trans here.stack.symm, saved 2, saved 3, saved 4, platform.1, platform.2⟩, .subtract boundary⟩
  | nonresidue a =>
    obtain ⟨out, path, step, ret, sp, saved, platform, boundary⟩ :=
      Nonresidue.execute c placed ctx d a here ready.1
    exact ⟨out, _, path, ⟨step, ret, sp.trans here.stack.symm, saved 2, saved 3, saved 4, platform.1, platform.2⟩, .twist boundary⟩

theorem site_output_cover {base : Addr} (c : Invocation base) (site : Site) (p : Addr)
    (hit : (site.destination.region (layout c.cpu)).Contains p) :
      (layout c.cpu).workRegion.Contains p ∨ (layout c.cpu).resultRegion.Contains p := by
  rcases site with ⟨d, op⟩
  have held := d.inside (valid_layout c) p hit
  cases d
  · exact .inr held
  · exact .inl held

theorem Context.after_call {base : Addr} (c : Invocation base) {s t : CPU} {events} {site : Site}
    (ctx : Context c.cpu s) (path : Path c.cpu s events t) (step : Step (layout c.cpu) site s.mem t.mem) :
    Context c.cpu t := by
  apply ctx.after_path c path
  intro p inPool
  apply step.frame p
  · exact fun h => c.stackPool p ⟨child_inside c p h, inPool⟩
  · intro h
    exact (site_output_cover c site p h).elim
      (fun work => c.stackPool p ⟨work_inside c p work, inPool⟩) (fun buffer => c.resultPool p ⟨buffer, inPool⟩)

inductive StagesTrace (initial : CPU) :
    CPU → List (Site × Nat) → List (List Access) → Prop where
  | nil (s) : StagesTrace initial s [] []
  | cons {s next : CPU} {site : Site} {offset : Nat} {rest : List (Site × Nat)}
      {nested tail : List (List Access)}
      (pointers : Pointers initial s) (i : Nat) (pc : s.pc = initial.pc + BitVec.ofNat 64 i)
      (certificate : checkStages i ((site, offset) :: rest) = true)
      (call : Dispatch initial s (enterSite site offset s) site offset (observations (arguments site ++ [Crypto.BlsFp12CyclotomicSquare.RISCV64.call site offset]) s))
      (child : ChildTrace initial (enterSite site offset s) site nested)
      (more : StagesTrace initial next rest tail) :
      StagesTrace initial s ((site, offset) :: rest)
        (observations (arguments site ++ [Crypto.BlsFp12CyclotomicSquare.RISCV64.call site offset]) s ++ (nested ++ tail))

structure StageResult (initial curr out : CPU) (sites : List (Site × Nat)) (finalValues : Values) (events : List (List Access)) : Prop where
  path : Path initial curr events out
  trace : StagesTrace initial curr sites events
  values : Realizes (layout initial) out.mem finalValues
  pointers : Pointers initial out
  cursor : out.pc = initial.pc + 556#64
  outside : ∀ p, ¬(layout initial).child.Contains p → ¬(layout initial).workRegion.Contains p →
    ¬(layout initial).resultRegion.Contains p → out.mem.cells p = curr.mem.cells p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem run_stages {base : Addr} (c : Invocation base)
    (sites : List (Site × Nat)) (i : Nat) (curr : CPU) (v final : Values)
    (loaded : Placed c.cpu curr) (ctx : Context c.cpu curr) (pointers : Pointers c.cpu curr)
    (pc : curr.pc = c.cpu.pc + BitVec.ofNat 64 i) (realizes : Realizes (layout c.cpu) curr.mem v)
    (aligned : alignSites sites = true) (arithmetic : runPlan v (sites.map Prod.fst) = some final)
    (certified : checkStages i sites = true) :
    ∃ out events, StageResult c.cpu curr out sites final events := by
  induction sites generalizing i curr v with
  | nil =>
    have atTail : i = 556 := beq_iff_eq.mp certified
    have solved : v = final := Option.some.inj arithmetic
    exact ⟨curr, [], .nil curr, .nil _, solved ▸ realizes, pointers, atTail ▸ pc, fun _ _ _ _ => rfl⟩
  | cons pair rest ih =>
    rcases pair with ⟨site, offset⟩
    have body := certified
    simp only [checkStages, Bool.and_eq_true, beq_iff_eq] at body
    simp only [alignSites, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at aligned
    have dispatched := dispatch c loaded pointers pc aligned.1 certified
    let child := enterSite site offset curr
    have innerCtx : Context c.cpu child :=
      ctx.after_path c dispatched.path (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) dispatched.sameMem)
    have childValues : Realizes (layout c.cpu) child.mem v := dispatched.sameMem.symm ▸ realizes
    cases found : site.operation.evaluate v with
    | none =>
      simp only [List.map_cons, runPlan, found] at arithmetic
      cases arithmetic
    | some value =>
      have evaluated := operation_evaluated found
      obtain ⟨first, firstFound⟩ := evaluated.first
      have ready : (readFp2 child.mem (site.operation.first.address (layout c.cpu))).canonical ∧
          ∀ b, site.operation.second = some b → (readFp2 child.mem (b.address (layout c.cpu))).canonical := by
        refine ⟨childValues.readable firstFound, ?_⟩
        intro b whereAt
        obtain ⟨second, secondFound⟩ := evaluated.second b whereAt
        exact childValues.readable secondFound
      obtain ⟨after, childEvents, childPath, result, childTrace⟩ :=
        child_execution c site (dispatched.path.keeps_placed loaded) innerCtx dispatched.placed ready
      have writtenHere : Step (layout c.cpu) site curr.mem after.mem := dispatched.sameMem ▸ result.value
      obtain ⟨w, proof, stored⟩ := result.value.sound
      have numeric := evaluated.agrees _ (fun _ _ => childValues.decode_read)
      have eq : w = value := Option.some.inj (proof.symm.trans numeric)
      have nextVal := realizes.store (valid_layout c) writtenHere value (by rwa [eq] at stored)
      have nextArith : runPlan (v.store value site.destination) (List.map Prod.fst rest) = some final := by
        simpa only [List.map_cons, runPlan, found, Option.bind_some] using arithmetic
      have afterPtrs : Pointers c.cpu after :=
        ⟨result.resultPointer.trans dispatched.pointer.result, result.leftPointer.trans dispatched.pointer.input, result.stack.trans dispatched.pointer.work⟩
      have afterPc : after.pc = c.cpu.pc + BitVec.ofNat 64 (offset + 4) := result.returns.trans dispatched.ret
      obtain ⟨out, events, tail⟩ := ih (offset+4) after (v.store value site.destination)
        (childPath.keeps_placed (dispatched.path.keeps_placed loaded))
        (innerCtx.after_call c childPath result.value) afterPtrs afterPc
        nextVal aligned.2 nextArith body.2
      refine ⟨out, _, dispatched.path.append (childPath.append tail.path),
        .cons pointers i pc certified dispatched childTrace tail.trace, tail.values,
        tail.pointers, tail.cursor, ?_⟩
      intro p childAway workAway resultAway
      apply (tail.outside p childAway workAway resultAway).trans
      exact writtenHere.frame p childAway
        (fun hit => (site_output_cover c site p hit).elim workAway resultAway)

end Crypto.BlsFp12CyclotomicSquare.RISCV64
