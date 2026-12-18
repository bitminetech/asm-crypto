import Proofs.BlsSimpleSwu.RISCVRegular
import Proofs.BlsSimpleSwu.RISCVCopyAccess
import Proofs.BlsSimpleSwu.RISCVCopyReplay
import Proofs.BlsSimpleSwu.ARMCopyValue

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2300000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (reduced product_reduced)
open Crypto.BlsSimpleSwu.ARM64 (copied_first)

variable {base : Addr} {s t : CPU}

def candidateX (origin : CPU) := firstX (denominator (scaled (parameter origin)))

theorem candidate_reduced (origin : CPU) : reduced (candidateX origin) := by
  unfold candidateX firstX
  split <;> exact product_reduced _ _

structure FirstCopy (base : Addr) (origin current : CPU) : Prop extends
    LocalState base origin current 262 where
  scale : read (layout origin) current.mem (.work 1) = scaled (parameter origin)
  first : read (layout origin) current.mem (.work 3) = candidateX origin
  x : read (layout origin) current.mem (.work 5) = candidateX origin

theorem first_copy_step (c : Invocation base) (h : Candidate base c.cpu s)
    {events : List (List Access)} (path : Replay base s events (copied false s)) :
    FirstCopy base c.cpu (copied false s) := by
  have d := trial_access (c := c) h.toLocalState
  have src : copySource false s = (Operand.work 3).addr (layout c.cpu) :=
    congrArg (· + 288#64) h.cursor.stack
  have dst : copyTarget false s = (Operand.work 5).addr (layout c.cpu) :=
    congrArg (· + 480#64) h.cursor.stack
  have keep (a : Operand) (ne : Operand.work 5 ≠ a) :
      read (layout c.cpu) (copied false s).mem a = read (layout c.cpu) s.mem a := by
    apply preserves_read (layout_valid c.toResources) ne
    intro p _ away
    apply d.outside
    rw [dst]
    exact away
  refine ⟨trial_state (c := c) h.toLocalState path,(keep _ (by decide)).trans h.scale,
    (keep _ (by decide)).trans h.value,?_⟩
  change (readFp2 (copied false s).mem ((Operand.work 5).addr (layout c.cpu))).values = _
  rw [d.done.memory,dst,src,copied_first _ _ _ _ (by decide) (by decide)]
  exact h.value

theorem paired_first_copy (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : Candidate base a.cpu s) (hb : Candidate base b.cpu t) :
    ∃ ev, ev.length = 75 ∧
      Path a.cpu s ev (copied false s) ∧ Path b.cpu t ev (copied false t) ∧
      FirstCopy base a.cpu (copied false s) ∧ FirstCopy base b.cpu (copied false t) := by
  have stack := ha.cursor.stack.trans ((congrArg (· - 992#64) same.stack).trans hb.cursor.stack.symm)
  have dst := ha.cursor.outputPointer.trans (same.outputAddress.trans hb.cursor.outputPointer.symm)
  obtain ⟨events,len,left,right⟩ := copy_paired false s t ha.cursor.pc hb.cursor.pc
    (ha.context.wrapper (c := a)) (hb.context.wrapper (c := b))
    (ha.context.executable (c := a)) (hb.context.executable (c := b)) stack dst
    (trial_access (c := a) ha.toLocalState) (trial_access (c := b) hb.toLocalState)
  exact ⟨events,len,wrapper_path a left ha.context,wrapper_path b right hb.context,first_copy_step a ha left,first_copy_step b hb right⟩

#print axioms candidate_reduced
#print axioms first_copy_step
#print axioms paired_first_copy

end Crypto.BlsSimpleSwu.RISCV64
