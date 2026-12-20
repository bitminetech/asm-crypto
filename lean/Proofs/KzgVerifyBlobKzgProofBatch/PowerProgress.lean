import Proofs.KzgVerifyBlobKzgProofBatch.Weights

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

structure Progress (v : Input) (r : Region) (m : Arm64.Memory) (a : Batch) (i : Nat)
    : Prop extends Randomized v r m a where
  bound : i ≤ v.blobs.size
  values : ∀ j (lt : j < i), residue m (cell r v.blobs.size j false).base =
    encodeValue (power (randomValue a) v.blobs.size j (lt.trans_le bound))

structure Write (r : Region) (n i : Nat) (products : Bool) (m t : Arm64.Memory) (x : Fr) : Prop where
  frame : Writes r (off products n i) 32 m t
  value : residue t (cell r n i products).base = encodeValue x

variable {v : Input} {r : Region} {m t : Arm64.Memory} {a : Batch} {i n cap : Nat} {x : Fr}
  {p : Bool}

theorem Write.before (h : Write r n i p m t x) {u : Arm64.Memory}
    (same : ∀ q, r.Contains q → m.cells q = u.cells q) :
    Write r n i p u t x :=
  ⟨fun q hit free => (h.frame q hit free).trans (same q hit),h.value⟩

theorem Progress.start (h : Randomized v r m a) : Progress v r m a 0 :=
  ⟨h,Nat.zero_le _,by intro j lt;omega⟩

theorem Progress.keep (h : Progress v r m a i) (ready : Ready r v.capacity v.blobs.size)
    (same : ∀ q, r.Contains q → t.cells q = m.cells q) : Progress v r t a i := by
  refine ⟨⟨h.rows.keep ready ?_,?_⟩,h.bound,?_⟩
  · exact fun j lt d q hit => same q ((Column.usable ready lt d).inside q hit)
  · exact (scalar_same (random_usable ready).valid rfl (fun q hit =>
      same q ((random_usable ready).inside q hit))).trans h.value
  · intro j lt
    have ok := usable ready (lt.trans_le h.bound) false
    exact (scalar_same ok.valid rfl (fun q hit => same q (ok.inside q hit))).trans (h.values j lt)

theorem Progress.step (h : Progress v r m a i) (ready : Ready r v.capacity v.blobs.size)
    (lt : i < v.blobs.size)
    (write : Write r v.blobs.size i false m t (power (randomValue a) v.blobs.size i lt)) :
    Progress v r t a (i+1) := by
  refine ⟨⟨keep_rows ready lt h.rows write.frame,
    (keep_random ready lt write.frame).trans h.value⟩,lt,?_⟩
  intro j earlier
  by_cases eq : j = i
  · subst j
    exact write.value
  · exact (keep_cell ready lt (by omega : j < v.blobs.size) (.inr eq) write.frame).trans
      (h.values _ (by omega))

theorem Progress.one (h : Randomized v r m a) (ready : Ready r v.capacity v.blobs.size)
    (lt : 0 < v.blobs.size) (write : Write r v.blobs.size 0 false m t Fr.one) :
    Progress v r t a 1 := by
  apply (Progress.start h).step ready lt
  rwa [first_power]

theorem power_mul (x : Fr) (n i : Nat) (lt : i+1 < n) :
    power x n i (by omega) * x = power x n (i+1) lt := by
  have eq := step_power x n i lt
  rw [multiplied] at eq
  exact (decoded _).symm.trans ((congrArg FrInverse.decode eq).trans (decoded _))

theorem Progress.next (h : Progress v r m a (i+1)) (ready : Ready r v.capacity v.blobs.size)
    (lt : i+1 < v.blobs.size)
    (write : Write r v.blobs.size (i+1) false m t
      (power (randomValue a) v.blobs.size i (by omega) * randomValue a)) :
    Progress v r t a (i+2) := by
  rw [power_mul _ _ _ lt] at write
  exact h.step ready lt write

theorem Progress.operands (h : Progress v r m a (i+1)) (lt : i+1 < v.blobs.size) :
    residue m (cell r v.blobs.size i false).base =
      encodeValue (power (randomValue a) v.blobs.size i (by omega)) ∧
    residue m (randomSlot r).base = encodeValue (randomValue a) :=
  ⟨h.values i (by omega),h.value⟩

#print axioms Write.before
#print axioms Progress.start
#print axioms Progress.keep
#print axioms Progress.step
#print axioms Progress.one
#print axioms power_mul
#print axioms Progress.next
#print axioms Progress.operands

end Crypto.Kzg.VerifyBlobKzgProofBatch.Weights
