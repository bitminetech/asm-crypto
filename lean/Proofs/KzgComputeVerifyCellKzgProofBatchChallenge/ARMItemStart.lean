import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMHeldStep
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMTransfer
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMItemSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMTestSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)

namespace Iteration
variable {s t v u w z : State} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}

variable {stk : Region}

def beforeTrace (base sp : Address) (b : Buffers) (q : Request) (j : Iteration) (k : Nat) : Trace :=
  j.atTest base sp q k ++
    j.argumentsTrace (base + BitVec.ofNat 64 (itemBlock j.phase).offset) sp b q k

theorem before_bound (base sp : Address) (b : Buffers) (q : Request) (j : Iteration) (k : Nat) :
    (j.beforeTrace base sp b q k).length ≤ 16 := by
  cases j <;> simp [beforeTrace,atTest,testEvents,argumentsTrace]

theorem last_eval {r t : Block} (path : Path base s [(r,s),(t,u)] v) : v = t.eval u := by
  cases path with
  | cons _ tail => cases tail with
    | cons _ later => cases later;rfl

theorem item_live (ctx : IndexMark.Context base b stk fixed s)
    (a : Compared s u b q j.phase i.val)
    (pos : Located base (itemBlock j.phase) u) :
    ((itemBlock j.phase).eval u).status = .Running := by
  have live := a.stable.status.trans ctx.live
  have write : ∀ p, b.scratch.Contains p → u.mem.canWrite p 1 = true := by
    rw [a.stable.memory]
    exact fun p hp => ctx.rights.write p (.inr (.inl hp))
  have lt : i.val < j.phase.count q := by rw [← j.count_eq a.head.data.ready.lengths];exact i.isLt
  cases j with
  | commit => exact (a.commit_args (i := i) write).1.status.trans live
  | proof => exact (a.proof_args (i := ⟨i.val,lt⟩)).1.status.trans live
  | cell => exact (a.parse_args (i := ⟨i.val,lt⟩) (base := base) pos).1.status.trans live

theorem checked_before (j : Iteration) (i : Fin (j.size q))
    (ctx : IndexMark.Context base b stk fixed s)
    (h : AtHead s b q j.phase i.val) (pos : Located base (testBlock j.phase) s) :
    ∃ v, ctx.Checked (j.beforeTrace base (s.sp) b q i.val) v ∧
      Pending base b q j i.val v ∧ v.sp = s.sp ∧
      ∀ root, EntryData root b q fixed → HeldFrame root b s v := by
  let u := compareCount s j.phase
  have lt : i.val < j.phase.count q := by rw [← j.count_eq h.data.ready.lengths];exact i.isLt
  have first := checked_test ctx h pos
  obtain ⟨_,_,here⟩ := h.item lt pos
  obtain ⟨v,path,a,pending,stack⟩ := j.prepare i h pos (fun p hp => ctx.rights.write p (.inr (.inl hp)))
  have eq : v = (itemBlock j.phase).eval u := last_eval path
  subst v
  have mem : u.mem = s.mem := a.stable.memory
  have write : ∀ p, b.scratch.Contains p → u.mem.canWrite p 1 = true := by
    rw [mem]
    exact fun p hp => ctx.rights.write p (.inr (.inl hp))
  have obs := args_observed a lt write
  refine ⟨_,?_,pending,stack,fun root e =>
    (a.stable.held root b).trans (args_held (i := i) e a here write)⟩
  have pc := here
  unfold Located at pc
  rw [pc,a.stable.stack] at obs
  rw [beforeTrace,← obs]
  have code : (imageAt base .wrapper).CodeLoaded u.mem := by rw [mem];exact ctx.code
  have path := (itemBlock j.phase).replay here code (item_live (i := i) ctx a here)
  have safe := args_safe ctx h.data.ready lt here
  have report := args_observed a lt write
  refine ⟨first.path.append path,?_⟩
  intro e hit
  rcases List.mem_append.mp hit with left|right
  · exact first.allowed e left
  · rw [report] at right
    exact safe e right

theorem scheduled_before (j : Iteration) (i : Fin (j.size q))
    (ctx : IndexMark.Context base b stk fixed s) (tick : Nat)
    (h : AtHead s b q j.phase i.val) (pos : Located base (testBlock j.phase) s) :
    ∃ v u, ctx.Executed tick (j.beforeTrace base (s.sp) b q i.val) v u ∧
      Pending base b q j i.val u ∧ u.sp = s.sp := by
  obtain ⟨v,proof,pending,level,_⟩ := j.checked_before i ctx h pos
  obtain ⟨u,run⟩ := proof.execute tick
  exact ⟨v,u,run,run.same.pending pending,
    run.same.stack.trans level⟩

#print axioms before_bound
#print axioms checked_before
#print axioms scheduled_before
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
