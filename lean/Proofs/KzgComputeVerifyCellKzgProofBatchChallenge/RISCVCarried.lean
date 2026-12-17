import Proofs.KzgComputeCells.RISCVReadable
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVItemPair
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.ComputeChallenge.RISCV64 (nested_holds)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.ComputeCells.RISCV64 (Holds sail_keeps sail_permissions sail_readable)

structure Carried (b : Buffers) (stk : Region) (fixed : Region → Prop)
    (s u : CPU) : Prop where
  shared : ∀ p, (ownership b stk fixed).shared p → u.mem.cells p = s.mem.cells p
  rights : AccessRights b stk fixed s → AccessRights b stk fixed u

variable {s u v : CPU} {b : Buffers} {q : Request} {stk : Region} {fixed : Region → Prop}
  {base : Address} {tick : Nat} {es : Trace}

theorem Carried.trans (h : Carried b stk fixed s u) (d : Carried b stk fixed u v) :
    Carried b stk fixed s v :=
  ⟨fun p hit => (d.shared p hit).trans (h.shared p hit),fun rights => d.rights (h.rights rights)⟩

theorem IndexMark.Context.carried (ctx : IndexMark.Context base b stk fixed s)
    (space : Allocation b q stk fixed) (path : ctx.Segment tick es u)
    (allowed : Allowed (ownership b stk fixed) es) : Carried b stk fixed s u := by
  obtain ⟨m,run,_,_⟩ := path
  have held (p : Address) (hit : (ownership b stk fixed).protected p) : Holds ctx.env p :=
    fun k z => (ctx.env.preserves k z p hit).symm
  refine ⟨?_,fun r => ⟨?_,?_⟩⟩
  · intro p hit
    apply sail_keeps run (fun op => ⟨.core op,rfl,rfl⟩) (held _ (.inl hit))
    exact fun e he a ha write => space.apart p hit ((allowed e he a ha).2.1 p write)
  · exact fun p hit => sail_readable run (fun op => ⟨.core op,rfl,rfl⟩) (held p hit) (r.read p hit)
  · intro p hit
    have perm := sail_permissions run (fun op => ⟨.core op,rfl,rfl⟩) (held p (.inr hit))
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm] using r.write p hit

namespace Iteration
variable {space : Allocation b q stk fixed} {env : Crypto.RISCV64.MemorySchedule (ownership b stk fixed).protected}
    {j : Iteration} {i : Fin (j.size q)} {xs : Record}
variable {ctx : ParseEntry.Context b stk fixed s} {last : Machine}

theorem Invoked.machine (run : Invoked base space env tick s ctx j i xs u last) :
    StateAgrees last u ∧ SystemRegistersAgree ctx.machine last := by
  cases run with
  | commit _ r | proof _ r => exact ⟨r.path.state,r.path.system⟩
  | cell _ r => exact r.path.2

theorem Invoked.carried (run : Invoked base space env tick s ctx j i xs u last) :
    Carried b stk fixed s u := by
  cases run with
  | commit h r | proof h r =>
    have held := fun p (hit : (ownership b stk fixed).protected p) =>
      nested_holds env tick h.grants hit
    refine ⟨?_,fun rights => ⟨?_,?_⟩⟩
    · intro p hit
      apply PointEntry.keeps h env tick r p (.inl hit)
      exact fun bad => space.apart p hit (h.grants.exclusive _ bad)
    · exact fun p hit => (r.path.run.caller_grants p (held p hit)).2 (rights.read p hit)
    · exact fun p hit => (r.path.run.caller_grants p (held p (.inr hit))).1.trans (rights.write p hit)
  | cell h r =>
    have held := fun p (hit : (ownership b stk fixed).protected p) =>
      nested_holds env tick h.grants hit
    refine ⟨?_,fun rights => ⟨?_,?_⟩⟩
    · intro p hit
      apply r.keeps p (.inl hit)
      exact fun bad => space.apart p hit (h.grants.exclusive _ bad)
    · exact fun p hit => sail_readable r.path.1 (fun op => ⟨.core (.core (.core op)),rfl,rfl⟩)
        (held p hit) (rights.read p hit)
    · intro p hit
      have perm := sail_permissions r.path.1 (fun op => ⟨.core (.core (.core op)),rfl,rfl⟩)
        (held p (.inr hit))
      simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm] using rights.write p hit

#print axioms Invoked.carried
end Iteration
#print axioms IndexMark.Context.carried
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
