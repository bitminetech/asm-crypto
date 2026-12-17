import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ItemPair
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexGate
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region)
open Iteration
namespace Coupled
variable {s t u : Cpu} {b : Buffers} {q : Request} {base : Address} {p : Phase}
    {stk : Region} {fixed : Region → Prop} {i : Nat} {j : Iteration}
    (a : Coupled (ownership b stk fixed) s u)
include a

theorem head (h : AtHead s b q p i) (sub : ∀ p, (locals s).Contains p → stk.Contains p) :
    AtHead u b q p i := by
  obtain ⟨work,cur⟩ := a.working h.data sub
  exact ⟨work,(cur _).trans h.position,h.bound⟩

theorem pending (h : Pending base b q j i s) (sub : ∀ p, (locals s).Contains p → stk.Contains p) :
    Pending base b q j i u := by
  obtain ⟨work,cur⟩ := a.working h.work sub
  refine ⟨a.pc.trans h.pc,?_,work,(cur _).trans h.index⟩
  have args := h.args
  cases j with
  | commit | proof => exact ⟨(a.regs _).trans args.1,(a.regs _).trans args.2⟩
  | cell => exact ⟨(a.regs _).trans args.1,(a.regs _).trans args.2.1,(a.regs _).trans args.2.2⟩

theorem word : statusWord u = statusWord s := a.regs _

theorem step {k : Fin (j.size q)} (h : Step base b q j k s) (sub : ∀ p, (locals s).Contains p → stk.Contains p) :
    Step base b q j k u := by
  cases h with
  | success ok state loc => exact .success ok (a.head state sub) (a.pc.trans loc)
  | failure bad ready loc status =>
    exact .failure bad ready (a.pc.trans loc) (by rw [a.word];exact status)

theorem indices (h : CheckedIndices base b q s) (sub : ∀ p, (locals s).Contains p → stk.Contains p) :
    CheckedIndices base b q u := by
  cases h with
  | good ok data loc => exact .good ok (a.head data sub) (a.pc.trans loc)
  | bad fail status pos work =>
    exact .bad fail (a.word.trans status) (a.pc.trans pos) (a.working work sub).1

theorem trans (d : Coupled (ownership b stk fixed) u t) :
    Coupled (ownership b stk fixed) s t :=
  ⟨d.pc.trans a.pc,fun r => (d.regs r).trans (a.regs r),
    d.live.trans a.live,d.platform.trans a.platform,d.direction.trans a.direction,
    fun p hit => (d.cell p hit).trans (a.cell p hit)⟩

#print axioms pending
#print axioms step
#print axioms indices
#print axioms trans
end Coupled
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
