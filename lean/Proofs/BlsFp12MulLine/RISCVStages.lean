import Proofs.BlsFp12MulLine.RISCVRotate
import Proofs.BlsFp12MulLine.RISCVAdd
import Proofs.BlsFp12MulLine.RISCVSub
import Proofs.BlsFp12MulLine.RISCVNonresidue

namespace Crypto.BlsFp12MulLine.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.BlsFp6Neg (readFp6 readFp2 fullRegion coefficientRegion)
open Crypto.BlsFp6Mul.RISCV64 (view)

inductive ChildTrace (start s : CPU) : Site → List (List Access) → Prop where
  | multiply {d : Destination} {a b : Operand} {p : Addr}
      (inv : BlsFp2Mul.RISCV64.Invocation p) (initial : inv.cpu = view (BlsFp2Mul.RISCV64.parameters s) s) :
      ChildTrace start s (.fp2 d (.multiply a b)) (BlsFp2Mul.RISCV64.trace inv.cpu)
  | add {d : Destination} {a b : Operand}
      (boundary : BlsFp2Add.RISCV64.Boundary (view (childScope start (.fp2 d (.add a b))) s)) :
      ChildTrace start s (.fp2 d (.add a b))
        (BlsFp2Add.RISCV64.observation (view (childScope start (.fp2 d (.add a b))) s))
  | subtract {d : Destination} {a b : Operand}
      (boundary : BlsFp2Sub.RISCV64.Boundary (view (childScope start (.fp2 d (.subtract a b))) s)) :
      ChildTrace start s (.fp2 d (.subtract a b))
        (BlsFp2Sub.RISCV64.observation (view (childScope start (.fp2 d (.subtract a b))) s))
  | twist {d : Destination} {a : Operand}
      (boundary : BlsFp2MulNr.RISCV64.Boundary (view (childScope start (.fp2 d (.twist a))) s)) :
      ChildTrace start s (.fp2 d (.twist a))
        (BlsFp2MulNr.RISCV64.observation (view (childScope start (.fp2 d (.twist a))) s))
  | add6 {d a b : Fp6Slot} (boundary : BlsFp6Add.RISCV64.Boundary s) :
      ChildTrace start s (.fp6 d (.add a b)) (BlsFp6Add.RISCV64.observation s)
  | subtract6 {d a b : Fp6Slot} (boundary : BlsFp6Sub.RISCV64.Boundary s) :
      ChildTrace start s (.fp6 d (.subtract a b)) (BlsFp6Sub.RISCV64.observation s)
  | rotate6 {d a : Fp6Slot} (boundary : BlsFp6MulV.RISCV64.Boundary s) (run : BlsFp6MulV.RISCV64.Run s) :
      ChildTrace start s (.fp6 d (.rotate a)) (BlsFp6MulV.RISCV64.observation s)

private theorem three_canonical (m : Arm64.Memory) (l : Layout) (a : Fp6Slot)
    (read : ∀ i : Fin 3, (readFp2 m ((a.operand i).address l)).canonical) :
    (readFp6 m (a.address l)).canonical := by
  simp only [Fp6Slot.coefficient_address] at read
  exact ⟨read 0, read 1, read 2⟩

set_option maxRecDepth 19000 in
set_option maxHeartbeats 5500000 in
theorem child_execution {base : Addr} (c : Invocation base) {s : CPU} (site : Site)
    (placed : Placed c.cpu s) (ctx : Context c.cpu s) (here : Located c.cpu s site)
    (ready : ∀ a ∈ site.reads, (readFp2 s.mem (a.address (layout c.cpu))).canonical) :
    ∃ out events, Path c.cpu s events out ∧ ChildResult c.cpu s out site ∧ ChildTrace c.cpu s site events := by
  cases site with
  | fp2 d op =>
    cases op with
    | multiply a b =>
      obtain ⟨out, events, path, step, ret, sp, saved, platform, p, inv, cpu, seen⟩ :=
        multiply_execution c placed ctx d a b here (ready a (by simp [Site.reads])) (ready b (by simp [Site.reads]))
      subst events
      exact ⟨out, _, path, ⟨step, ret, sp.trans here.stack.symm, saved 2, saved 3, saved 4, platform.1, platform.2⟩, .multiply inv cpu⟩
    | add a b =>
      obtain ⟨out, path, step, ret, sp, saved, platform, boundary⟩ :=
        Add.execute c placed ctx d a b here (ready a (by simp [Site.reads])) (ready b (by simp [Site.reads]))
      exact ⟨out, _, path, ⟨step, ret, sp.trans here.stack.symm, saved 2, saved 3, saved 4, platform.1, platform.2⟩, .add boundary⟩
    | subtract a b =>
      obtain ⟨out, path, step, ret, sp, saved, platform, boundary⟩ :=
        Sub.execute c placed ctx d a b here (ready a (by simp [Site.reads])) (ready b (by simp [Site.reads]))
      exact ⟨out, _, path, ⟨step, ret, sp.trans here.stack.symm, saved 2, saved 3, saved 4, platform.1, platform.2⟩, .subtract boundary⟩
    | twist a =>
      obtain ⟨out, path, step, ret, sp, saved, platform, boundary⟩ :=
        Nonresidue.execute c placed ctx d a here (ready a (by simp [Site.reads]))
      exact ⟨out, _, path, ⟨step, ret, sp.trans here.stack.symm, saved 2, saved 3, saved 4, platform.1, platform.2⟩, .twist boundary⟩
  | fp6 d op =>
    cases op with
    | add a b =>
      have ca := three_canonical s.mem (layout c.cpu) a (fun i => ready _ (by fin_cases i <;> simp [Site.reads]))
      have cb := three_canonical s.mem (layout c.cpu) b (fun i => ready _ (by fin_cases i <;> simp [Site.reads]))
      obtain ⟨path, result, boundary⟩ := Add6.execute c d a b placed ctx here ca cb
      exact ⟨_, _, path, result, .add6 boundary⟩
    | subtract a b =>
      have ca := three_canonical s.mem (layout c.cpu) a (fun i => ready _ (by fin_cases i <;> simp [Site.reads]))
      have cb := three_canonical s.mem (layout c.cpu) b (fun i => ready _ (by fin_cases i <;> simp [Site.reads]))
      obtain ⟨path, result, boundary⟩ := Sub6.execute c d a b placed ctx here ca cb
      exact ⟨_, _, path, result, .subtract6 boundary⟩
    | rotate a =>
      have ca := three_canonical s.mem (layout c.cpu) a (fun i => ready _ (by fin_cases i <;> simp [Site.reads]))
      obtain ⟨path, result, bound, run⟩ := Rotate.execution c d a here placed ctx ca
      exact ⟨_, _, path, result, .rotate6 bound run⟩

theorem site_output_cover {base : Addr} (c : Invocation base) (site : Site) (p : Addr) :
    (site.outputRegion (layout c.cpu)).Contains p →
      (layout c.cpu).workRegion.Contains p ∨ (layout c.cpu).stateRegion.Contains p := by
  intro hit
  cases site with
  | fp2 d op =>
    have held := (Operand.writable d).inside (valid_layout c) p hit
    cases d with
    | scratch i => exact .inl held
    | accumulator i => exact .inr held
  | fp6 d op =>
    have held := d.inside (valid_layout c) p hit
    cases d with
    | scratch i => exact .inl held
    | accumulator i => exact .inr held

theorem Context.after_call {base : Addr} (c : Invocation base) {s t : CPU} {events} {site : Site}
    (ctx : Context c.cpu s) (path : Path c.cpu s events t) (step : Step (layout c.cpu) site s.mem t.mem) :
    Context c.cpu t := by
  apply ctx.after_path c path
  intro p inPool
  apply step.frame p
  · exact fun h => c.stackPool p ⟨child_inside c p h, inPool⟩
  · intro h
    exact (site_output_cover c site p h).elim
      (fun work => c.stackPool p ⟨work_inside c p work, inPool⟩) (fun buffer => c.statePool p ⟨buffer, inPool⟩)

theorem stages_initialized : checked [] (stages.map Prod.fst) = true :=
  (show stages.map Prod.fst = plan from rfl).symm ▸ checked_plan

inductive StagesTrace (initial : CPU) :
    CPU → List (Site × Nat) → List (List Access) → Prop where
  | nil (s) : StagesTrace initial s [] []
  | cons {s next : CPU} {site : Site} {offset : Nat} {rest : List (Site × Nat)}
      {nested tail : List (List Access)}
      (pointers : Pointers initial s) (i : Nat) (pc : s.pc = initial.pc + BitVec.ofNat 64 i)
      (certificate : checkStages i ((site, offset) :: rest) = true)
      (call : Dispatch initial s (enterSite site offset s) site offset (observations (arguments site ++ [Crypto.BlsFp12MulLine.RISCV64.call site offset]) s))
      (child : ChildTrace initial (enterSite site offset s) site nested)
      (more : StagesTrace initial next rest tail) :
      StagesTrace initial s ((site, offset) :: rest)
        (observations (arguments site ++ [Crypto.BlsFp12MulLine.RISCV64.call site offset]) s ++ (nested ++ tail))

structure StageResult (initial curr out : CPU) (sites : List (Site × Nat)) (events : List (List Access)) : Prop where
  path : Path initial curr events out
  trace : StagesTrace initial curr sites events
  flow : Flow (layout initial) (sites.map Prod.fst) curr.mem out.mem
  pointers : Pointers initial out
  cursor : out.pc = initial.pc + 506#64
  outside : ∀ p, ¬(layout initial).child.Contains p → ¬(layout initial).workRegion.Contains p →
    ¬(layout initial).stateRegion.Contains p → out.mem.cells p = curr.mem.cells p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem run_stages {base : Addr} (c : Invocation base)
    (sites : List (Site × Nat)) (i : Nat) (curr : CPU) (written : List Operand)
    (loaded : Placed c.cpu curr) (ctx : Context c.cpu curr) (pointers : Pointers c.cpu curr)
    (pc : curr.pc = c.cpu.pc + BitVec.ofNat 64 i) (can : Canonical (layout c.cpu) curr.mem written)
    (aligned : alignSites sites = true) (init : checked written (sites.map Prod.fst) = true)
    (certified : checkStages i sites = true) :
    ∃ out events, StageResult c.cpu curr out sites events := by
  induction sites generalizing i curr written with
  | nil =>
    have atTail : i = 506 := beq_iff_eq.mp certified
    exact ⟨curr, [], .nil curr, .nil _, .nil _, pointers, atTail ▸ pc, fun _ _ _ _ => rfl⟩
  | cons pair rest ih =>
    rcases pair with ⟨site, offset⟩
    have body := certified
    simp only [checkStages, Bool.and_eq_true, beq_iff_eq] at body
    simp only [alignSites, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at aligned
    simp only [List.map_cons, checked, Bool.and_eq_true] at init
    have dispatched := dispatch c loaded pointers pc aligned.1 certified
    let child := enterSite site offset curr
    have innerCtx : Context c.cpu child :=
      ctx.after_path c dispatched.path (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) dispatched.sameMem)
    have ready : ∀ a ∈ site.reads, (readFp2 child.mem (a.address (layout c.cpu))).canonical := by
      intro a present
      rw [dispatched.sameMem]
      exact can a (List.all_eq_true.mp init.1 a present)
    obtain ⟨after, childEvents, childPath, result, childTrace⟩ :=
      child_execution c site (dispatched.path.keeps_placed loaded) innerCtx dispatched.placed ready
    have writtenHere : Step (layout c.cpu) site curr.mem after.mem := dispatched.sameMem ▸ result.value
    have afterPtrs : Pointers c.cpu after :=
      ⟨result.resultPointer.trans dispatched.pointer.accumulator, result.leftPointer.trans dispatched.pointer.line, result.stack.trans dispatched.pointer.work⟩
    have afterPc : after.pc = c.cpu.pc + BitVec.ofNat 64 (offset + 4) := result.returns.trans dispatched.ret
    obtain ⟨out, events, tail⟩ := ih (offset+4) after (site.writes ++ written)
      (childPath.keeps_placed (dispatched.path.keeps_placed loaded))
      (innerCtx.after_call c childPath result.value) afterPtrs afterPc
      (writtenHere.canonical (valid_layout c) can) aligned.2 init.2 body.2
    refine ⟨out, _, dispatched.path.append (childPath.append tail.path),
      .cons pointers i pc certified dispatched childTrace tail.trace, .cons writtenHere tail.flow,
      tail.pointers, tail.cursor, ?_⟩
    intro p childAway workAway resultAway
    apply (tail.outside p childAway workAway resultAway).trans
    exact writtenHere.frame p childAway
      (fun hit => (site_output_cover c site p hit).elim workAway resultAway)

end Crypto.BlsFp12MulLine.RISCV64
