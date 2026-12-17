import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86HeldStep
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Transfer
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ItemSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86TestSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)

namespace Iteration
variable {s t v u w z : Cpu} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}
variable {adx : Bool} {auth : Authority}
open Crypto.X86_64.FieldReplay (loaded)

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

theorem checked_before (j : Iteration) (i : Fin (j.size q))
    (ctx : IndexMark.Context base b stk fixed s)
    (h : AtHead s b q j.phase i.val) (pos : Located base (testBlock j.phase) s) (valid : BranchTargets base) :
    ∃ v, ctx.Checked (j.beforeTrace base (s.regs.get .rsp) b q i.val) v ∧
      Pending base b q j i.val v ∧ v.regs.get .rsp = s.regs.get .rsp ∧
      ∀ root, EntryData root b q fixed → HeldFrame root b s v := by
  let u := compareCount s j.phase
  have lt : i.val < j.phase.count q := by rw [← j.count_eq h.data.ready.lengths];exact i.isLt
  have first := checked_test ctx h pos valid
  obtain ⟨_,_,here⟩ := h.item lt pos valid
  obtain ⟨v,path,a,pending,stack⟩ := j.prepare i h pos valid
  have eq : v = (itemBlock j.phase).eval u := last_eval path
  subst v
  have mem : u.mem = s.mem := a.stable.memory
  have obs := args_observed a
  have pc := here
  unfold Located at pc
  rw [pc,a.stable.stack] at obs
  rw [beforeTrace,← obs]
  have code : loaded x86Instructions base u := by unfold loaded;rw [mem];exact ctx.code
  have path := (itemBlock j.phase).replay here code ctx.text (args_grants ctx a lt) pending.work.live
  have total := first.path.append path
  refine ⟨_,⟨total,total.borrowed_accesses ctx.scope⟩,pending,stack,?_⟩
  intro root e
  exact (a.stable.held root b first.path.keeps_platform).trans
    (args_held (i := i) e a here path.keeps_platform)

theorem scheduled_before (j : Iteration) (i : Fin (j.size q))
    (ctx : IndexMark.Context base b stk fixed s) (tick : Nat)
    (h : AtHead s b q j.phase i.val) (pos : Located base (testBlock j.phase) s) (valid : BranchTargets base) :
    ∃ v u, ctx.Executed tick (j.beforeTrace base (s.regs.get .rsp) b q i.val) v u ∧
      Pending base b q j i.val u ∧ u.regs.get .rsp = s.regs.get .rsp := by
  obtain ⟨v,proof,pending,level,_⟩ := j.checked_before i ctx h pos valid
  obtain ⟨u,run⟩ := proof.execute tick
  have sub : ∀ p, (locals v).Contains p → stk.Contains p := by
    have eq : locals v = locals s := by rw [locals,locals,level]
    rw [eq]
    exact ctx.inside
  exact ⟨v,u,run,run.same.pending pending sub,
    (run.same.regs .rsp).trans level⟩

#print axioms before_bound
#print axioms checked_before
#print axioms scheduled_before
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
