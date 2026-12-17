import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMAdmission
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
abbrev Record := Trace

variable {stk : Region}
inductive Invoked (base : Address) (space : Allocation b q stk fixed)
    (env : BorrowEnvironment (ownership b stk fixed) (fun _ => True)) (tick : Nat) (u : State) :
    (j : Iteration) → Fin (j.size q) → Record → State → Prop where
  | commit {k : Fin q.m} {es : Record} {w : State}
      (h : PointEntry b q (.commitment k) stk fixed (CallSite.validate.target base) u)
      (actual : PointEntry.Run h space env tick es w) :
      Invoked base space env tick u .commit k es w
  | proof {k : Fin q.proofs.size} {es : Record} {w : State}
      (h : PointEntry b q (.proof k) stk fixed (CallSite.proof.target base) u)
      (actual : PointEntry.Run h space env tick es w) :
      Invoked base space env tick u .proof k es w
  | cell {k : Fin q.cells.size} {es : Trace} {w : State}
      (h : ParseEntry b q k stk fixed (CallSite.parse.target base) u)
      (actual : ParseEntry.Run h space env tick es w) :
      Invoked base space env tick u .cell k es w

def limit := Crypto.KzgValidateG1.ARM64.instructionBound + 276 * 64 + 21

variable {env : BorrowEnvironment (ownership b stk fixed) (fun _ => True)} {tick : Nat} {es : Record}

theorem Invoked.bounds {space : Allocation b q stk fixed}
    (actual : Invoked base space env tick u j i es w) :
    es.length ≤ limit ∧ Allowed (ownership b stk fixed) es := by
  cases actual with
  | commit h a | proof h a =>
    exact ⟨le_trans a.bound (by unfold limit;omega),PointEntry.allowed h space env tick a⟩
  | cell h a =>
    refine ⟨?_,a.allowed⟩
    unfold limit
    have := a.bound
    omega

theorem Invoked.response (a : EntryData s b q fixed) (l : Launch s v u j.site.call base)
    {env : BorrowEnvironment (ownership b (stack s) fixed) (fun _ => True)}
    (actual : Invoked base a.regions env tick u j i es w) :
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
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
