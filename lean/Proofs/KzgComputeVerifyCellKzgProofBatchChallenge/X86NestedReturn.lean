import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Launch
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Resume
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Region Address Authority)

variable {s v u w : Cpu} {b : Buffers} {q : Request} {fixed : Region → Prop}
  {base : Address} {c : CallSite} {tick : Nat}

variable {auth : Authority} {adx : Bool}

variable {env : Crypto.X86_64.Environment (ownership b (stack s) fixed)}

namespace Launch
variable (h : Launch s v u c base) (a : EntryData s b q fixed)
include h a

theorem preserved (ready : b.Ready q) (after : b.Stable q (byteView u.mem) (byteView w.mem)) :
    b.Stable q (byteView v.mem) (byteView w.mem) := by
  have before := h.stable a ready
  exact ⟨fun r hr => (before.inputs r hr).trans (after.inputs r hr),
    before.request.trans after.request,before.table.trans after.table,before.output.trans after.output⟩

theorem point_return {item : PointItem q} {es : Trace}
    (entry : PointEntry b q item (stack s) fixed (c.target base) adx auth u)
    (actual : PointEntry.Run entry a.regions env tick es w) :
    w.rip = c.link base ∧ (statusWord w = 0 ↔ item.ok) ∧
    Restored v w ∧ b.Stable q (byteView v.mem) (byteView w.mem) := by
  have r := actual.result
  refine ⟨r.abi.returnPC.trans h.link,PointEntry.accepted entry a.regions env tick actual,?_,h.preserved a entry.ready (PointEntry.stable entry a.regions env tick actual)⟩
  have kept : Same (byteView u.mem) (byteView w.mem) (locals (saved s)) := by
    intro p hit
    apply Crypto.BlsKeyValidatePoint.X86_64.byteView_cells
    refine PointEntry.keeps entry a.regions env tick actual p (.inr (.inl (a.local_inside p hit))) ?_
    rintro (st|dest)
    · exact h.frame.localArea 2568 (by decide) p ⟨st,hit⟩
    · exact a.regions.stackStorage p ⟨a.local_inside p hit,entry.point_inside p dest⟩
  rw [← h.localEq] at kept
  exact ⟨r.abi.stack.trans h.sp,r.abi.live,h.localData.trans kept,
    (r.abi.saved 0).trans h.saved0,
    (r.abi.saved 1).trans h.saved1,
    (r.abi.saved 2).trans h.saved2,
    (r.abi.saved 3).trans h.saved3,
    (r.abi.saved 4).trans h.saved4,
    (r.abi.saved 5).trans h.saved5⟩

theorem parse_return {i : Fin q.cells.size} {es : Trace}
    (entry : ParseEntry b q i (stack s) fixed (c.target base) auth u)
    (actual : ParseEntry.Run entry a.regions env tick es w) :
    w.rip = c.link base ∧ (statusWord w = 0 ↔ q.cellOK i) ∧
    Restored v w ∧ b.Stable q (byteView v.mem) (byteView w.mem) := by
  have r := actual.result
  refine ⟨r.returned.trans h.link,actual.accepted,?_,h.preserved a entry.ready actual.stable⟩
  have kept : Same (byteView u.mem) (byteView w.mem) (locals (saved s)) := by
    intro p hit
    apply Crypto.BlsKeyValidatePoint.X86_64.byteView_cells
    refine actual.keeps p (.inr (.inl (a.local_inside p hit))) ?_
    rintro (st|dest)
    · exact h.frame.localArea 200 (by decide) p ⟨st,hit⟩
    · exact a.regions.stackStorage p ⟨a.local_inside p hit,entry.work p dest⟩
  rw [← h.localEq] at kept
  exact ⟨r.stack.trans h.sp,r.live,h.localData.trans kept,
    (r.saved 0).trans h.saved0,
    (r.saved 1).trans h.saved1,
    (r.saved 2).trans h.saved2,
    (r.saved 3).trans h.saved3,
    (r.saved 4).trans h.saved4,
    (r.saved 5).trans h.saved5⟩

#print axioms point_return
#print axioms parse_return
end Launch
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
