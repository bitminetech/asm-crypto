import Proofs.KzgVerifyBlobKzgProofBatch.PowerProgress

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

def powers (a : Batch) (n : Nat) := computePowers (randomValue a) n
def products (a : Batch) (n : Nat) := Array.zipWith (· * ·) a.2.2.1 (powers a n)

theorem products_size {n : Nat} {a : Batch} (aligned : Aligned n a) :
    (products a n).size = n := by
  have zs : a.2.2.1.size = n := aligned.2.2.1
  simp [products,powers,zs]

structure Powers (v : Input) (r : Region) (m : Arm64.Memory) (a : Batch) : Prop where
  rows : Rows v r m v.blobs.size a
  table : ∀ i (lt : i < v.blobs.size), residue m (cell r v.blobs.size i false).base =
    encodeValue (power (randomValue a) v.blobs.size i lt)

structure Products (v : Input) (r : Region) (m : Arm64.Memory) (a : Batch) (i : Nat)
    : Prop extends Powers v r m a where
  bound : i ≤ v.blobs.size
  values : ∀ j (lt : j < i), residue m (cell r v.blobs.size j true).base =
    encodeValue ((products a v.blobs.size)[j]'(by rw [products_size rows.toPrefix.aligned];omega))

variable {v : Input} {r : Region} {m t : Arm64.Memory} {a : Batch} {i n : Nat}

theorem Progress.finish (h : Progress v r m a v.blobs.size) : Powers v r m a :=
  ⟨h.rows,h.values⟩

theorem Powers.start (h : Powers v r m a) : Products v r m a 0 :=
  ⟨h,Nat.zero_le _,by intro j lt;omega⟩

theorem Powers.operand (h : Powers v r m a) (lt : i < v.blobs.size) :
    residue m (Column.zs.cell r v.blobs.size i).base =
      encodeValue (a.2.2.1[i]'(lt.trans_eq h.rows.toPrefix.aligned.2.2.1.symm)) := by
  obtain ⟨x,stored,mem⟩ := h.rows.memory i lt
  rw [(Array.getElem?_eq_some_iff.mp stored.2.2.1).choose_spec]
  exact mem.z

theorem Products.step (h : Products v r m a i) (ready : Ready r v.capacity v.blobs.size)
    (lt : i < v.blobs.size)
    (write : Write r v.blobs.size i true m t
      ((a.2.2.1[i]'(lt.trans_eq h.rows.toPrefix.aligned.2.2.1.symm)) *
        power (randomValue a) v.blobs.size i lt)) :
    Products v r t a (i+1) := by
  refine ⟨⟨keep_rows ready lt h.rows write.frame,?_⟩,lt,?_⟩
  · intro j earlier
    exact (keep_cell ready lt earlier (q := false) (.inl (by decide)) write.frame).trans
      (h.table j earlier)
  · intro j earlier
    by_cases eq : j = i
    · subst j
      simp only [products,Array.getElem_zipWith]
      exact write.value
    · exact (keep_cell ready lt (by omega : j < v.blobs.size) (.inr eq) write.frame).trans
        (h.values _ (by omega))

theorem Products.keep (h : Products v r m a i) (ready : Ready r v.capacity v.blobs.size)
    (same : ∀ q, r.Contains q → t.cells q = m.cells q) : Products v r t a i := by
  have kept (p : Bool) (j : Nat) (lt : j < v.blobs.size) :
      residue t (cell r v.blobs.size j p).base = residue m (cell r v.blobs.size j p).base :=
    scalar_same (usable ready lt p).valid rfl fun q hit => same q ((usable ready lt p).inside q hit)
  exact ⟨⟨h.rows.keep ready (fun j lt d q hit => same q ((Column.usable ready lt d).inside q hit)),
    fun j lt => (kept false j lt).trans (h.table j lt)⟩,h.bound,
    fun j lt => (kept true j (lt.trans_le h.bound)).trans (h.values j lt)⟩

#print axioms products_size
#print axioms Progress.finish
#print axioms Powers.start
#print axioms Powers.operand
#print axioms Products.step
#print axioms Products.keep

end Crypto.Kzg.VerifyBlobKzgProofBatch.Weights
