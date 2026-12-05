import Proofs.BlsFp6Mul.X86ShortBounds
import Proofs.BlsFp6Mul.X86Child
import Proofs.BlsFp6Mul.X86Context

namespace Crypto.BlsFp6Mul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.BlsFp6Mul

theorem initialized_plan : Crypto.BlsFp6Mul.initialized [] stages = true := by decide +kernel

inductive StagesTrace (start : Cpu) (a : Authority) :
    Cpu → List (Site × Nat) → List Event → Prop where
  | nil (s) : StagesTrace start a s [] []
  | cons {s args child next : Cpu} {site : Site} {offset : Nat} {rest : List (Site × Nat)}
      {head nested tail : List Event}
      (pointers : Pointers start s) (pos : Nat) (pc : s.rip = start.rip + BitVec.ofNat 64 pos)
      (certificate : checkStages pos ((site, offset) :: rest) = true)
      (call : Dispatched start s args child site offset a head)
      (sub : ChildTrace child a site.operation nested)
      (more : StagesTrace start a next rest tail) :
      StagesTrace start a s ((site, offset) :: rest) (head ++ (nested ++ tail))

structure StageResult (start curr out : Cpu) (authority : Authority)
    (sites : List (Site × Nat)) (events : List Event) : Prop where
  path : Path start authority curr events out
  trace : StagesTrace start authority curr sites events
  flow : Flow (layout start) (sites.map Prod.fst) (byteView curr.mem) (byteView out.mem)
  pointers : Pointers start out
  context : Context start out
  placed : Placed start out authority
  cursor : out.rip = start.rip + 601#64
  live : out.ms = none
  outside : ∀ p, ¬ (layout start).child.Contains p → ¬(workRegion (layout start)).Contains p →
    (byteView out.mem).cells p = (byteView curr.mem).cells p

private theorem restored_ptrs {start s args child next : Cpu} {a : Authority} {site : Site}
    {off : Nat} {head obs : List Event} (d : Dispatched start s args child site off a head)
    (result : ChildResult start child next a site obs)
    (fixed : child = callState site off start.rip args) : Pointers start next := by
  have preserved (r : GPR) (away : .rsp ≠ r) : child.regs.get r = args.regs.get r := by
    rw [fixed, callState, Regs.get_set_ne _ _ _ _ away]
  exact ⟨(result.saved 0).trans ((preserved .rbx (by decide)).trans d.pointers.output),
    (result.saved 1).trans ((preserved .rbp (by decide)).trans d.pointers.left),
    (result.saved 2).trans ((preserved .r12 (by decide)).trans d.pointers.right), result.stack⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6800000 in
theorem run_stages {base : Val} (c : Invocation base)
    (sites : List (Site × Nat)) (i : Nat) (curr : Cpu) (written : List (Fin 8))
    (loaded : Placed c.cpu curr c.authority) (ctx : Context c.cpu curr)
    (pointers : Pointers c.cpu curr) (live : curr.ms = none)
    (pc : curr.rip = c.cpu.rip + BitVec.ofNat 64 i)
    (can : CanonicalMemory (layout c.cpu) (byteView curr.mem) written)
    (bounds : siteBounds sites = true) (init : Crypto.BlsFp6Mul.initialized written sites = true)
    (certified : checkStages i sites = true) :
    ∃ out events, StageResult c.cpu curr out c.authority sites events := by
  induction sites generalizing i curr written with
  | nil =>
    have atTail : i = 601 := beq_iff_eq.mp certified
    exact ⟨curr, [], .nil curr, .nil curr, .nil _, pointers, ctx, loaded, atTail ▸ pc, live, fun _ _ _ => rfl⟩
  | cons pair rest ih =>
    rcases pair with ⟨site, offset⟩
    have body := certified
    simp only [checkStages, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at body
    simp only [siteBounds, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at bounds
    simp only [Crypto.BlsFp6Mul.initialized, Bool.and_eq_true] at init
    obtain ⟨callEvents, call⟩ := dispatch c loaded pointers live pc bounds.1 certified
    let args := callArguments site curr
    let child := callState site offset c.cpu.rip args
    have place : Placed c.cpu child c.authority := loaded.of_cells c.codeValid (fun j p code =>
      call_outside c call p (fun inChild => c.stackCode j p ⟨child_inside c p inChild, code⟩))
    have context : Context c.cpu child := Context.of_cells c ctx (fun p inPool =>
      call_outside c call p (fun inChild => c.stackPool p ⟨child_inside c p inChild, inPool⟩))
    have ready (op : Operand) (used : op ∈ site.operation.inputs) :
        reduced (read (layout c.cpu) (byteView child.mem) op) := by
      have same : read (layout c.cpu) (byteView child.mem) op = read (layout c.cpu) (byteView curr.mem) op := by
        apply congrArg BlsFp2Add.Coefficients.values
        apply BlsFp6Neg.fp2_bytes_agree _ _ (operand_valid (valid_layout c) op)
        exact fun p held => call_outside c call p (fun both => fp2_outside_child c op p ⟨both, held⟩)
      rw [same]
      exact can.read_ready op (List.all_eq_true.mp init.1 _ used)
    obtain ⟨next, childEvents, result⟩ := child_execution c site place context call.entry ready
    have firstOperand (op : Operand) :
        read (layout c.cpu) (byteView child.mem) op = read (layout c.cpu) (byteView curr.mem) op := by
      apply congrArg BlsFp2Add.Coefficients.values
      apply BlsFp6Neg.fp2_bytes_agree _ _ (operand_valid (valid_layout c) op)
      exact fun p h => call_outside c call p (fun both => fp2_outside_child c op p ⟨both, h⟩)
    have transition : Step (layout c.cpu) site (byteView curr.mem) (byteView next.mem) := by
      refine ⟨result.step.value.trans ?_, fun p hs ho => (result.step.cells p hs ho).trans (call_outside c call p hs)⟩
      cases site.operation <;> simp only [Operation.concrete, firstOperand]
    obtain ⟨out, events, tail⟩ := ih _ next (site.output :: written)
      (place.after_step c result.step) (context.after_step c result.step)
      (restored_ptrs call result rfl) result.live (result.returns.trans call.continuation)
      (can.after_step (valid_layout c) transition) bounds.2 init.2 body.2
    refine ⟨out, callEvents ++ (childEvents ++ events), call.path.append (result.path.append tail.path),
      .cons pointers i pc certified call result.trace tail.trace, .step transition tail.flow,
      tail.pointers, tail.context, tail.placed, tail.cursor, tail.live, ?_⟩
    intro p awayFrame awayWork
    exact (tail.outside p awayFrame awayWork).trans
      (transition.cells p awayFrame (fun hit => awayWork (operand_inside (valid_layout c) (.scratch site.output) p hit)))

end Crypto.BlsFp6Mul.X86_64
