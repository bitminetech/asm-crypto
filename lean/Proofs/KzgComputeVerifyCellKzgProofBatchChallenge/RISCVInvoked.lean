import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVAdmission
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.RISCV64.SailPort

namespace Iteration
variable {s t v u w z : CPU} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}
open Crypto.KzgValidateG1.RISCV64 (Event)
abbrev Record := List Event

variable {stk : Region}
inductive Invoked (base : Address) (space : Allocation b q stk fixed)
    (env : Crypto.RISCV64.MemorySchedule (ownership b stk fixed).protected) (tick : Nat) (u : CPU) (ctx : ParseEntry.Context b stk fixed u) :
    (j : Iteration) → Fin (j.size q) → Record → CPU → Machine → Prop where
  | commit {k : Fin q.m} {es : Record} {w : CPU} {last : Machine}
      (h : PointEntry b q (.commitment k) stk fixed (CallSite.validate.target base) u)
      (actual : PointEntry.Run h env tick ctx.machine last es w) :
      Invoked base space env tick u ctx .commit k es w last
  | proof {k : Fin q.proofs.size} {es : Record} {w : CPU} {last : Machine}
      (h : PointEntry b q (.proof k) stk fixed (CallSite.proof.target base) u)
      (actual : PointEntry.Run h env tick ctx.machine last es w) :
      Invoked base space env tick u ctx .proof k es w last
  | cell {k : Fin q.cells.size} {es : Trace} {w : CPU} {last : Machine}
      (h : ParseEntry b q k stk fixed (CallSite.parse.target base) u)
      (actual : ParseEntry.Run h space env tick ctx es w last) :
      Invoked base space env tick u ctx .cell k (es.map Event.baseline) w last

def limit := Crypto.KzgValidateG1.RISCV64.instructionBound + 2048 * 64 + 36

variable {env : Crypto.RISCV64.MemorySchedule (ownership b stk fixed).protected} {tick : Nat} {es : Record}
    {ctx : ParseEntry.Context b stk fixed u} {last : Machine}
def Safe (sc : Crypto.Baseline.BorrowScope) (es : Record) := ∀ e ∈ es, Event.owned sc e

theorem of_baseline {sc : Crypto.Baseline.BorrowScope} {xs : Trace} (h : Allowed sc xs) :
    Safe sc (xs.map Event.baseline) := by
  intro e hit a seen
  obtain ⟨access,ha,rfl⟩ := List.mem_map.mp hit
  change a ∈ access.map Crypto.RISCV64.memoryEvent at seen
  obtain ⟨item,hi,rfl⟩ := List.mem_map.mp seen
  exact h _ ha _ hi

theorem Invoked.bounds {space : Allocation b q stk fixed}
    (actual : Invoked base space env tick u ctx j i es w last) :
    es.length ≤ limit ∧ Safe (ownership b stk fixed) es := by
  cases actual with
  | commit h a | proof h a =>
    exact ⟨le_trans a.bound (by unfold limit;omega),PointEntry.allowed h env tick a⟩
  | cell h a =>
    refine ⟨?_,of_baseline a.allowed⟩
    rw [List.length_map]
    have := a.bound
    unfold limit
    omega

theorem Invoked.response (a : EntryData s b q fixed) (l : Launch s v u j.site.call base)
    {env : Crypto.RISCV64.MemorySchedule (ownership b (stack s) fixed).protected} {ctx : ParseEntry.Context b (stack s) fixed u}
    (actual : Invoked base a.regions env tick u ctx j i es w last) :
    Response base b q j i v w := by
  cases actual with
  | commit h run =>
    obtain ⟨link,ok,abi,mem⟩ := l.point_return a h run
    exact ⟨link,ok,abi,mem,fun _ => rfl⟩
  | proof h run =>
    obtain ⟨link,ok,abi,mem⟩ := l.point_return a h run
    exact ⟨link,ok,abi,mem,fun _ => rfl⟩
  | cell h run =>
    obtain ⟨link,ok,abi,mem⟩ := l.parse_return a h run
    refine ⟨link,ok,abi,mem,?_⟩
    change statusWord w ≠ 0 → statusWord w = 10
    have status := run.status
    change statusWord w = BlobToPoly.status _ at status
    rw [status,BlobToPoly.status]
    split <;> simp

#print axioms Invoked.bounds
#print axioms Invoked.response
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
