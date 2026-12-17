import Proofs.KzgComputeCells.ARMReadable
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMItemPair
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.ComputeChallenge.ARM64 (nested_holds)
open Crypto.Kzg.ComputeCells.ARM64 (Holds linked_keeps linked_readable linked_permissions)

structure Carried (b : Buffers) (stk : Region) (fixed : Region → Prop)
    (s u : State) : Prop where
  shared : ∀ p, (ownership b stk fixed).shared p → u.mem.cells p = s.mem.cells p
  rights : AccessRights b stk fixed s → AccessRights b stk fixed u

variable {s u v : State} {b : Buffers} {q : Request} {stk : Region} {fixed : Region → Prop}
  {base : Address} {tick : Nat} {es : Trace}

theorem Carried.trans (h : Carried b stk fixed s u) (d : Carried b stk fixed u v) :
    Carried b stk fixed s v :=
  ⟨fun p hit => (d.shared p hit).trans (h.shared p hit),fun rights => d.rights (h.rights rights)⟩

theorem IndexMark.Context.carried (ctx : IndexMark.Context base b stk fixed s)
    (space : Allocation b q stk fixed) (path : ctx.Segment tick es u)
    (allowed : Allowed (ownership b stk fixed) es) : Carried b stk fixed s u := by
  have held (p : Address) (hit : (ownership b stk fixed).protected p) : Holds ctx.env p :=
    fun k z => (ctx.env.cells k z trivial p hit).symm
  refine ⟨?_,fun r => ⟨?_,?_⟩⟩
  · intro p hit
    apply linked_keeps path (held _ (.inl hit))
    exact fun e he write => space.apart p hit ((allowed e he).2.1 p write)
  · exact fun p hit => linked_readable path (held p hit) (r.read p hit)
  · intro p hit
    have perm := linked_permissions path (held p (.inr hit))
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm] using r.write p hit

namespace Iteration
variable {space : Allocation b q stk fixed} {env : BorrowEnvironment (ownership b stk fixed) (fun _ => True)}
    {j : Iteration} {i : Fin (j.size q)} {xs : Record}

theorem Invoked.carried (run : Invoked base space env tick s j i xs u) :
    Carried b stk fixed s u := by
  cases run with
  | commit h r | proof h r =>
    have held := fun p (hit : (ownership b stk fixed).protected p) =>
      nested_holds env tick h.grants hit
    refine ⟨?_,fun rights => ⟨?_,?_⟩⟩
    · intro p hit
      apply PointEntry.keeps h space env tick r p (.inl hit)
      exact fun bad => space.apart p hit (h.grants.exclusive _ bad)
    · exact fun p hit => linked_readable r.path (held p hit) (rights.read p hit)
    · intro p hit
      have perm := linked_permissions r.path (held p (.inr hit))
      simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm] using rights.write p hit
  | cell h r =>
    have held := fun p (hit : (ownership b stk fixed).protected p) =>
      nested_holds env tick h.grants hit
    refine ⟨?_,fun rights => ⟨?_,?_⟩⟩
    · intro p hit
      apply r.keeps p (.inl hit)
      exact fun bad => space.apart p hit (h.grants.exclusive _ bad)
    · exact fun p hit => linked_readable r.path (held p hit) (rights.read p hit)
    · intro p hit
      have perm := linked_permissions r.path (held p (.inr hit))
      simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm] using rights.write p hit

#print axioms Invoked.carried
end Iteration
#print axioms IndexMark.Context.carried
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
