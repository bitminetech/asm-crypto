import Proofs.KzgVerifyCellKzgProofBatch.Outcome
import Proofs.KzgVerifyCellKzgProofBatch.Layout

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch

open Crypto.BlsMillerLoop (Unchanged)
open BatchResult (required)

structure Publication (l : Layout) (v : Input) (m n : Arm64.Memory) (status : BitVec 64) : Prop where
  code : status = (reference v).1
  value : ∀ b, (reference v).2 = some b → n.read64 l.result = if b then 1 else 0
  rollback : (reference v).2 = none → Unchanged m n l.out
  inputs : ∀ i, Unchanged m n (l.source i)
  capacity : status = 1 ↔ v.capacity < required v.commitments.size

variable {v : Input} {l : Layout} {m n : Arm64.Memory} {status : BitVec 64}

theorem absent (h : (reference v).2 = none) : (reference v).1 ≠ 0 := by
  intro zero
  have eq : reference v = (0,none) := Prod.ext zero h
  have e := (exits _ _).mpr eq
  cases e

theorem capacity (v : Input) : (reference v).1 = 1 ↔ v.capacity < required v.commitments.size := by
  constructor
  · intro eq
    by_contra bad
    exact (BatchResult.sufficient _ (Nat.le_of_not_lt bad)) eq
  · intro short
    exact congrArg Prod.fst (show reference v = (1,none) from BatchResult.short _ short)

theorem publication (value : Option Bool) (ok : reference v = (status,value))
    (written : ∀ b, value = some b → n.read64 l.result = if b then 1 else 0)
    (kept : status ≠ 0 → Unchanged m n l.out)
    (inputs : ∀ i, Unchanged m n (l.source i)) : Publication l v m n status := by
  have code : status = (reference v).1 := (congrArg Prod.fst ok).symm
  refine ⟨code,?_,?_,inputs,code.symm ▸ capacity v⟩
  · rw [ok]
    exact written
  · intro miss
    exact kept (code.symm ▸ absent miss)

#print axioms absent
#print axioms capacity
#print axioms publication
end Crypto.Kzg.VerifyCellKzgProofBatch
