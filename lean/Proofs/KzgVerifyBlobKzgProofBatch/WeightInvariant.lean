import Proofs.KzgVerifyBlobKzgProofBatch.WeightOperands

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Weights

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot Ready Usable)
open Crypto.Kzg.BatchInverse (residue scalar_same)
open Crypto.Kzg.FrInverse (encode encodeValue)
open Crypto.Kzg.FrSub (ScalarBytes)
open Transcript (randomSlot randomValue Randomized Writes)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computePowers size_computePowers)

open Crypto.Kzg.G1Fft (HasPoint same_point)

def firstResult (r : Region) := slot r 524352 144
def First (r : Region) (m : Arm64.Memory) (n : Nat) (a : Batch) :=
  HasPoint m (firstResult r) (combine a.2.2.2.2.2 (powers a n))

def Invariant (p : Bool) (v : Input) (r : Region) (m : Arm64.Memory) (a : Batch) (i : Nat) :=
  if p then Products v r m a i ∧ First r m v.blobs.size a else Progress v r m a i

variable {r : Region} {v : Input} {a : Batch} {m t : Arm64.Memory} {n i cap : Nat} {p : Bool}

theorem First.keep (h : First r m n a) (ready : Ready r cap n)
    (same : ∀ q, (firstResult r).Contains q → t.cells q = m.cells q) :
    First r t n a := by
  have ok := ready.usable 524352 144 (by decide) (by have := ready.space;omega)
  exact HasPoint.move h (same_point ok.valid rfl same)

theorem Invariant.keep (h : Invariant p v r m a i) (ready : Ready r v.capacity v.blobs.size)
    (same : ∀ q, r.Contains q → t.cells q = m.cells q) : Invariant p v r t a i := by
  cases p
  · exact Progress.keep h ready same
  · have ok := ready.usable 524352 144 (by decide) (by have := ready.space;omega)
    change Products v r m a i ∧ First r m v.blobs.size a at h
    exact And.intro (h.1.keep ready same) (h.2.keep ready (fun q hit => same q (ok.inside q hit)))

theorem Invariant.step (h : Invariant p v r m a i) (ready : Ready r v.capacity v.blobs.size)
    (lt : i < v.blobs.size) (pos : p = false → 0 < i)
    (call : ∀ x y, Arguments r v.blobs.size i p m x y →
      Write r v.blobs.size i p m t (x*y)) : Invariant p v r t a (i+1) := by
  cases p
  · cases i with
    | zero => exact (Nat.lt_irrefl 0 (pos rfl)).elim
    | succ j =>
      change Progress v r m a (j+1) at h
      exact h.next ready lt (call _ _ (h.args lt))
  · change Products v r m a i ∧ First r m v.blobs.size a at h
    have write := call _ _ (h.1.args lt)
    refine And.intro (h.1.step ready lt write) (h.2.keep ready ?_)
    exact write.frame.before ready (room ready lt true) (by simp [off,start];omega)

theorem Invariant.bound (h : Invariant p v r m a i) : i ≤ v.blobs.size := by
  cases p
  · exact Progress.bound h
  · exact Products.bound (And.left (show Products v r m a i ∧ First r m v.blobs.size a from h))

#print axioms First.keep
#print axioms Invariant.keep
#print axioms Invariant.step
#print axioms Invariant.bound

end Crypto.Kzg.VerifyBlobKzgProofBatch.Weights
