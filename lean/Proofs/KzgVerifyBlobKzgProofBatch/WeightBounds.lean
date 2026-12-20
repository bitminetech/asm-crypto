import Proofs.KzgVerifyBlobKzgProofBatch.WeightInvariant

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Weights
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encoded_canonical)
open Crypto.Kzg.FrSub (modulus)

structure Bounds (r x y z : Region) (m : Arm64.Memory) : Prop where
  one : x.Valid
  two : y.Valid
  three : z.Valid
  xAlign : x.base.toNat % 8 = 0
  yAlign : y.base.toNat % 8 = 0
  zAlign : z.base.toNat % 8 = 0
  first : z.Disjoint x
  second : z.Disjoint y
  inside : ∀ q, x.Contains q ∨ y.Contains q ∨ z.Contains q → r.Contains q
  canonical : residue m y.base < modulus

variable {p : Bool} {v : Input} {r : Region} {m t : Arm64.Memory} {a : Batch} {i : Nat}

theorem Invariant.bounds (h : Invariant p v r m a i)
    (ready : Ready r v.capacity v.blobs.size) (lt : i < v.blobs.size)
    (pos : p = false → 0 < i) (same : ∀ q, r.Contains q → t.cells q = m.cells q) :
    Bounds r (left r v.blobs.size i p) (right r v.blobs.size i p) (cell r v.blobs.size i p) t := by
  have prior := h.keep ready same
  obtain ⟨one,two,fst,snd⟩ := operands ready lt pos
  have w := usable ready lt p
  refine ⟨one,two,w.valid,?_,?_,w.aligned,fun q b => fst q b.symm,
    fun q b => snd q b.symm,inside ready lt p,?_⟩
  · cases p
    · exact (usable ready (show i-1 < v.blobs.size by omega) false).aligned
    · exact (Column.usable ready lt .zs).aligned
  · cases p
    · exact (random_usable ready).aligned
    · exact (usable ready lt false).aligned
  · cases p
    · cases i with
      | zero => exact (Nat.lt_irrefl _ (pos rfl)).elim
      | succ j =>
        change Progress v r t a (j+1) at prior
        rw [(prior.args lt).snd]
        exact encoded_canonical _
    · change Products v r t a i ∧ First r t v.blobs.size a at prior
      rw [(prior.1.args lt).snd]
      exact encoded_canonical _

#print axioms Invariant.bounds
end Crypto.Kzg.VerifyBlobKzgProofBatch.Weights
