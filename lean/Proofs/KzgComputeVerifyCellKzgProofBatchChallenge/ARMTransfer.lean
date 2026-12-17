import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMItemPair
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMIndexGate
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region)
open Iteration
namespace Coupled
variable {s t u : State} {b : Buffers} {q : Request} {base : Address} {p : Phase}
    {stk : Region} {fixed : Region → Prop} {i : Nat} {j : Iteration}
    (a : Coupled (ownership b stk fixed) s u)
include a

theorem head (h : AtHead s b q p i) :
    AtHead u b q p i := by
  obtain ⟨work,cur⟩ := a.working h.data
  exact ⟨work,(cur _).trans h.position,h.bound⟩

theorem pending (h : Pending base b q j i s) :
    Pending base b q j i u := by
  obtain ⟨work,cur⟩ := a.working h.work
  refine ⟨a.pc.trans h.pc,?_,work,(cur _).trans h.index⟩
  have args := h.args
  cases j with
  | commit | proof => exact ⟨(a.regs _).trans args.1,(a.regs _).trans args.2⟩
  | cell => exact ⟨(a.regs _).trans args.1,(a.regs _).trans args.2.1,(a.regs _).trans args.2.2⟩

theorem word : statusWord u = statusWord s := a.regs _

theorem step {k : Fin (j.size q)} (h : Step base b q j k s) :
    Step base b q j k u := by
  cases h with
  | success ok state loc => exact .success ok (a.head state) (a.pc.trans loc)
  | failure bad ready loc status =>
    exact .failure bad ready (a.pc.trans loc) (by rw [a.word];exact status)

theorem indices (h : CheckedIndices base b q s) :
    CheckedIndices base b q u := by
  cases h with
  | good ok data loc => exact .good ok (a.head data) (a.pc.trans loc)
  | bad fail status pos work =>
    exact .bad fail (a.word.trans status) (a.pc.trans pos) (a.working work).1

theorem trans (d : Coupled (ownership b stk fixed) u t) :
    Coupled (ownership b stk fixed) s t :=
  ⟨d.pc.trans a.pc,d.stack.trans a.stack,d.status.trans a.status,
    fun r => (d.regs r).trans (a.regs r),a.fixed.trans d.fixed,
    fun p hit => (d.cell p hit).trans (a.cell p hit)⟩

#print axioms pending
#print axioms step
#print axioms indices
#print axioms trans
end Coupled
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
