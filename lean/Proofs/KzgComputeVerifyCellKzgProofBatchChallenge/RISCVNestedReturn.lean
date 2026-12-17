import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVLaunch
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVResume
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Region Address Authority)
open Crypto.RISCV64.SailPort

variable {s v u w : CPU} {b : Buffers} {q : Request} {fixed : Region → Prop}
  {base : Address} {c : CallSite} {tick : Nat}

variable {env : Crypto.RISCV64.MemorySchedule (ownership b (stack s) fixed).protected}

namespace Launch
variable (h : Launch s v u c base) (a : EntryData s b q fixed)
include h a

theorem preserved (ready : b.Ready q) (after : b.Stable q u.mem w.mem) :
    b.Stable q v.mem w.mem := by
  have before := h.stable a ready
  exact ⟨fun r hr => (before.inputs r hr).trans (after.inputs r hr),
    before.request.trans after.request,before.table.trans after.table,before.output.trans after.output⟩

theorem point_return {item : PointItem q} {es : List Crypto.KzgValidateG1.RISCV64.Event} {m last : Machine}
    (entry : PointEntry b q item (stack s) fixed (c.target base) u)
    (actual : PointEntry.Run entry env tick m last es w) :
    w.pc = c.link base ∧ (statusWord w = 0 ↔ item.ok) ∧
    Restored v w ∧ b.Stable q v.mem w.mem := by
  have r := actual.path.value
  refine ⟨r.pc.trans h.link,PointEntry.accepted entry env tick actual,?_,h.preserved a entry.ready (PointEntry.stable entry a.regions env tick actual)⟩
  exact ⟨r.stack.trans h.sp,r.gp.trans h.gp,r.tp.trans h.tp,
    (r.saved ⟨2,9#5⟩ (by decide)).trans h.saved0,
    (r.saved ⟨3,18#5⟩ (by decide)).trans h.saved1,
    (r.saved ⟨4,19#5⟩ (by decide)).trans h.saved2,
    (r.saved ⟨5,20#5⟩ (by decide)).trans h.saved3,
    (r.saved ⟨6,21#5⟩ (by decide)).trans h.saved4,
    (r.saved ⟨7,22#5⟩ (by decide)).trans h.saved5,
    (r.saved ⟨8,23#5⟩ (by decide)).trans h.saved6,
    (r.saved ⟨9,24#5⟩ (by decide)).trans h.saved7,
    (r.saved ⟨10,25#5⟩ (by decide)).trans h.saved8,
    (r.saved ⟨11,26#5⟩ (by decide)).trans h.saved9⟩

theorem parse_return {i : Fin q.cells.size} {es : Trace}
    {ctx : ParseEntry.Context b (stack s) fixed u} {last : Machine}
    (entry : ParseEntry b q i (stack s) fixed (c.target base) u)
    (actual : ParseEntry.Run entry a.regions env tick ctx es w last) :
    w.pc = c.link base ∧ (statusWord w = 0 ↔ q.cellOK i) ∧
    Restored v w ∧ b.Stable q v.mem w.mem := by
  have r := actual.result
  refine ⟨r.returned.trans h.link,actual.accepted,?_,h.preserved a entry.ready actual.stable⟩
  exact ⟨r.stack.trans h.sp,(r.fixed 3#5 (by decide)).trans h.gp,(r.fixed 4#5 (by decide)).trans h.tp,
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

#print axioms point_return
#print axioms parse_return
end Launch
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
