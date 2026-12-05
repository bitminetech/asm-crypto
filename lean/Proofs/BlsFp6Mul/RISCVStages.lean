import Proofs.BlsFp6Mul.RISCVShortBounds
import Proofs.BlsFp6Mul.RISCVDispatch
import Proofs.BlsFp6Mul.StageAlgebra

namespace Crypto.BlsFp6Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.AES128CTR.RISCV64 (Op run_keeps_register observations)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside words_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem initialized_plan : Crypto.BlsFp6Mul.initialized [] stages = true := by decide +kernel

structure ChildResult (start s out : CPU) (site : Site) (events : List (List Access)) : Prop where
  path : Path start s events out
  step : Step (layout start) site s.mem out.mem
  returns : out.pc = s.reg 1#5
  stack : out.reg 2#5 = (layout start).work
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  platform : out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5

def ChildExecutor (trace : CPU → Operation → List (List Access) → Prop) :=
  ∀ {base : Addr} (c : Invocation base) {s : CPU} (site : Site)
    (placed : Placed c.cpu s) (ctx : Context c.cpu s) (go : Located c.cpu s site),
    (∀ a ∈ site.operation.inputs, reduced (read (layout c.cpu) s.mem a)) →
    ∃ out events, ChildResult c.cpu s out site events ∧ trace s site.operation events

private theorem enter_keeps (site : Site) (offset : Nat) (s : CPU) (r : Reg)
    (held : r = 3#5 ∨ r = 4#5) :
    (enterSite site offset s).reg r = s.reg r := by
  unfold enterSite callArguments
  have jump : (call site offset).registerTarget = some 1#5 := rfl
  rw [Op.keeps_register _ _ _ (by rw [jump]; rcases held with rfl | rfl <;> decide)]
  apply run_keeps_register
  have addr (d source : Reg) (off : Nat) : (address d source off).registerTarget = some d := by
    unfold address
    split <;> rfl
  rcases site with ⟨i, op⟩
  cases op <;>
    simp (config := {decide := true}) only [arguments, Operation.inputs, List.zip_cons_cons, List.zip_nil_right,
      List.zip_nil_left, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  all_goals
    intro instruction member
    first
    | rcases member with h | h | h <;> rw [h, addr] <;> rcases held with rfl | rfl <;> decide
    | rcases member with h | h <;> rw [h, addr] <;> rcases held with rfl | rfl <;> decide

inductive StagesTrace (trace : CPU → Operation → List (List Access) → Prop) (start : CPU) :
    CPU → List (Site × Nat) → List (List Access) → Prop where
  | nil (s) : StagesTrace trace start s [] []
  | cons {s child next : CPU} {site : Site} {offset : Nat} {rest : List (Site × Nat)}
      {head nested tail : List (List Access)}
      (pointers : Pointers start s) (pos : Nat) (pc : s.pc = start.pc + BitVec.ofNat 64 pos)
      (certificate : checkStages pos ((site, offset) :: rest) = true)
      (launch : Dispatch start s child site offset head)
      (first : head = observations (arguments site ++ [call site offset]) s)
      (sub : trace child site.operation nested)
      (more : StagesTrace trace start next rest tail) :
      StagesTrace trace start s ((site, offset) :: rest) (head ++ (nested ++ tail))

structure StageResult (trace : CPU → Operation → List (List Access) → Prop) (start curr out : CPU)
    (sites : List (Site × Nat)) (events : List (List Access)) : Prop where
  path : Path start curr events out
  trace : StagesTrace trace start curr sites events
  flow : Flow (layout start) (sites.map Prod.fst) curr.mem out.mem
  pointers : Pointers start out
  context : Context start out
  placed : Placed start out
  cursor : out.pc = start.pc + 312#64
  platform : out.reg 3#5 = curr.reg 3#5 ∧ out.reg 4#5 = curr.reg 4#5
  outside : ∀ p, ¬ (layout start).child.Contains p → ¬(workRegion (layout start)).Contains p →
    out.mem.cells p = curr.mem.cells p

set_option maxRecDepth 17000 in
theorem Context.after_path {base : Addr} (c : Invocation base) {s out : CPU} {events : List (List Access)}
    (ctx : Context c.cpu s) (path : Path c.cpu s events out)
    (cells : ∀ p, (constants c.cpu).Contains p → out.mem.cells p = s.mem.cells p) :
    Context c.cpu out := by
  refine ⟨fun a h => path.permission a (ctx.grants a h), ?_, ?_⟩
  · have fit : (shortPool c.cpu).Valid :=
      slice_valid _ 0 48 c.poolValid (by change 48 ≤ 56; decide) (by decide)
    have agreement : readWords out.mem (shortPool c.cpu).base = readWords s.mem (shortPool c.cpu).base :=
      words_agree out.mem s.mem fit (fun p hit => cells p (short_pool_inside c p hit))
    change readWords out.mem ((constants c.cpu).base + 0#64) =
      readWords s.mem ((constants c.cpu).base + 0#64) at agreement
    rw [BitVec.add_zero] at agreement
    exact agreement.trans ctx.modulus
  · have fits := slice_valid _ 48 8 c.poolValid (by change 48+8 ≤ 56; decide) (by decide)
    apply Eq.trans _ ctx.inverse
    apply read64_eq_of_cells
    intro j
    exact cells _ (slice_inside _ 48 8 c.poolValid (by change 48+8 ≤ 56; decide) (by decide) _
      (caller_region_contains_offset _ fits j.val j.isLt))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem run_stages {base : Addr} (c : Invocation base)
    {trace : CPU → Operation → List (List Access) → Prop} (exec : ChildExecutor trace)
    (sites : List (Site × Nat)) (i : Nat) (curr : CPU) (written : List (Fin 8))
    (loaded : Placed c.cpu curr) (ctx : Context c.cpu curr)
    (pointers : Pointers c.cpu curr) (pc : curr.pc = c.cpu.pc + BitVec.ofNat 64 i)
    (can : CanonicalMemory (layout c.cpu) curr.mem written)
    (aligned : alignSites sites = true) (init : Crypto.BlsFp6Mul.initialized written sites = true)
    (certified : checkStages i sites = true) :
    ∃ out events, StageResult trace c.cpu curr out sites events := by
  induction sites generalizing i curr written with
  | nil =>
    have atTail : i = 312 := beq_iff_eq.mp certified
    exact ⟨curr, [], .nil curr, .nil curr, .nil _, pointers, ctx, loaded, atTail ▸ pc, ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
  | cons pair rest ih =>
    rcases pair with ⟨site, offset⟩
    have body := certified
    simp only [checkStages, Bool.and_eq_true, beq_iff_eq] at body
    simp only [alignSites, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at aligned
    simp only [Crypto.BlsFp6Mul.initialized, Bool.and_eq_true] at init
    have launched := dispatch c loaded pointers pc aligned.1 certified
    let child := enterSite site offset curr
    have place := launched.path.keeps_placed loaded
    have context : Context c.cpu child := by
      refine ⟨?_, ?_, ?_⟩
      · intro a h; rw [launched.sameMem]; exact ctx.grants a h
      · rw [launched.sameMem]; exact ctx.modulus
      · rw [launched.sameMem]; exact ctx.inverse
    have ready (op : Operand) (used : op ∈ site.operation.inputs) :
        reduced (read (layout c.cpu) child.mem op) := by
      rw [launched.sameMem]
      exact can.read_ready op (List.all_eq_true.mp init.1 _ used)
    obtain ⟨next, inner, execution, sub⟩ := exec c site place context launched.placed ready
    have transition := execution.step
    rw [launched.sameMem] at transition
    have kept : Pointers c.cpu next :=
      ⟨(execution.saved 2).trans launched.pointer.result, (execution.saved 3).trans launched.pointer.left,
        (execution.saved 4).trans launched.pointer.right, execution.stack⟩
    have context' := context.after_path c execution.path (fun p h =>
      execution.step.cells p (fun child => c.stackPool p ⟨child_inside c p child, h⟩)
        (fun out => c.stackPool p ⟨work_inside c p (operand_inside (valid_layout c) (.scratch site.output) p out), h⟩))
    obtain ⟨out, events, rest⟩ := ih _ next (site.output :: written)
      (execution.path.keeps_placed place) context' kept (execution.returns.trans launched.ret)
      (can.after_step (valid_layout c) transition) aligned.2 init.2 body.2
    refine ⟨out, _, launched.path.append (execution.path.append rest.path),
      .cons pointers i pc certified launched rfl sub rest.trace, .step transition rest.flow,
      rest.pointers, rest.context, rest.placed, rest.cursor, ?_, ?_⟩
    · exact ⟨rest.platform.1.trans (execution.platform.1.trans (enter_keeps site offset curr _ (.inl rfl))),
        rest.platform.2.trans (execution.platform.2.trans (enter_keeps site offset curr _ (.inr rfl)))⟩
    · intro p awayFrame awayWork
      exact (rest.outside p awayFrame awayWork).trans
        (transition.cells p awayFrame (fun h => awayWork (operand_inside (valid_layout c) (.scratch site.output) p h)))

end Crypto.BlsFp6Mul.RISCV64
