import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMLaunch
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMResume
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Region Address Authority)

variable {s v u w : State} {b : Buffers} {q : Request} {fixed : Region → Prop}
  {base : Address} {c : CallSite} {tick : Nat}

variable {env : Crypto.ARM64.Imported.BorrowEnvironment (ownership b (stack s) fixed) (fun _ => True)}

namespace Launch
variable (h : Launch s v u c base) (a : EntryData s b q fixed)
include h a

theorem preserved (ready : b.Ready q) (after : b.Stable q u.mem w.mem) :
    b.Stable q v.mem w.mem := by
  have before := h.stable a ready
  exact ⟨fun r hr => (before.inputs r hr).trans (after.inputs r hr),
    before.request.trans after.request,before.table.trans after.table,before.output.trans after.output⟩

theorem point_return {item : PointItem q} {es : Trace}
    (entry : PointEntry b q item (stack s) fixed (c.target base) u)
    (actual : PointEntry.Run entry a.regions env tick es w) :
    w.pc = c.link base ∧ (statusWord w = 0 ↔ item.ok) ∧
    Restored v w ∧ b.Stable q v.mem w.mem := by
  have r := actual.result
  refine ⟨r.pc.trans h.link,PointEntry.accepted entry a.regions env tick actual,?_,h.preserved a entry.ready (PointEntry.stable entry a.regions env tick actual)⟩
  have fixed : FixedCPU u w := ⟨r.platform.1,r.platform.2.1,r.platform.2.2.1,r.platform.2.2.2⟩
  exact ⟨r.stack.trans h.sp,r.live,h.fixed.trans fixed,
    (r.saved 2).trans h.saved0,
    (r.saved 3).trans h.saved1,
    (r.saved 4).trans h.saved2,
    (r.saved 5).trans h.saved3,
    (r.saved 6).trans h.saved4,
    (r.saved 7).trans h.saved5,
    (r.saved 8).trans h.saved6,
    (r.saved 9).trans h.saved7,
    (r.saved 10).trans h.saved8,
    (r.saved 11).trans h.saved9⟩

theorem parse_return {i : Fin q.cells.size} {es : Trace}
    (entry : ParseEntry b q i (stack s) fixed (c.target base) u)
    (actual : ParseEntry.Run entry a.regions env tick es w) :
    w.pc = c.link base ∧ (statusWord w = 0 ↔ q.cellOK i) ∧
    Restored v w ∧ b.Stable q v.mem w.mem := by
  have r := actual.result
  refine ⟨r.returned.trans h.link,actual.accepted,?_,h.preserved a entry.ready actual.stable⟩
  have fixed : FixedCPU u w := ⟨congrFun r.abi.nonvolatile 0,r.abi.vectors,r.abi.fpsr,r.abi.threadPointer⟩
  exact ⟨r.abi.stack.trans h.sp,r.live,h.fixed.trans fixed,
    (congrFun r.abi.nonvolatile 1).trans h.saved0,
    (congrFun r.abi.nonvolatile 2).trans h.saved1,
    (congrFun r.abi.nonvolatile 3).trans h.saved2,
    (congrFun r.abi.nonvolatile 4).trans h.saved3,
    (congrFun r.abi.nonvolatile 5).trans h.saved4,
    (congrFun r.abi.nonvolatile 6).trans h.saved5,
    (congrFun r.abi.nonvolatile 7).trans h.saved6,
    (congrFun r.abi.nonvolatile 8).trans h.saved7,
    (congrFun r.abi.nonvolatile 9).trans h.saved8,
    (congrFun r.abi.nonvolatile 10).trans h.saved9⟩

#print axioms point_return
#print axioms parse_return
end Launch
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
