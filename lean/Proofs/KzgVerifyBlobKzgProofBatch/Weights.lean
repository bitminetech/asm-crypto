import Proofs.KzgVerifyBlobKzgProofBatch.RandomValue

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

def start (products : Bool) (n : Nat) := 532480 + (if products then 384 else 352) * n
def off (products : Bool) (n i : Nat) := start products n + 32 * i
def cell (r : Region) (n i : Nat) (products : Bool) := slot r (off products n i) 32

variable {r : Region} {n i j cap : Nat} {p q : Bool} {m t : Arm64.Memory}

theorem base (r : Region) (n i : Nat) (p : Bool) :
    (slot r (start p n) (32*n)).base + BitVec.ofNat 64 (32 * i) = (cell r n i p).base := by
  change r.base + BitVec.ofNat 64 (8 + start p n) + _ =
    r.base + BitVec.ofNat 64 (8 + (start p n + 32 * i))
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc]

theorem scalar (l : Linear) (r : Region) (n i : Nat) (m : Arm64.Memory) :
    Fft.cells (l.request r n).table m i = residue m (cell r n i (l == .products)).base := by
  unfold Fft.cells
  have step := congrArg (residue m) (base r n i (l == .products))
  cases l <;> exact step

theorem room (h : Ready r cap n) (lt : i < n) (p : Bool) :
    8 + off p n i + 32 ≤ r.bytes := by
  have := h.space
  cases p <;> simp [off,start] <;> omega

theorem usable (h : Ready r cap n) (lt : i < n) (p : Bool) : Usable r (off p n i) 32 := by
  apply h.usable _ _ _ (room h lt p)
  cases p <;> simp [off,start] <;> omega

theorem separate (h : Ready r cap n) (left : i < n) (right : j < n) (ne : p ≠ q ∨ i ≠ j) :
    (cell r n i p).Disjoint (cell r n j q) := by
  have order : off p n i + 32 ≤ off q n j ∨ off q n j + 32 ≤ off p n i := by
    cases p <;> cases q <;> simp [off,start] at ne ⊢ <;> omega
  rcases order with eq | eq
  · exact h.separate eq (room h right q)
  · exact fun a hit => h.separate eq (room h left p) a hit.symm

theorem random_usable (h : Ready r cap n) : Usable r 524288 32 :=
  h.usable _ _ (by decide) (by have := h.space;omega)

theorem random_free (h : Ready r cap n) (lt : i < n) (p : Bool) :
    (randomSlot r).Disjoint (cell r n i p) := by
  apply h.separate _ (room h lt p)
  cases p <;> simp [off,start] <;> omega

theorem keep_rows {v : Input} {a : Batch} (h : Ready r v.capacity v.blobs.size)
    (lt : i < v.blobs.size) (rows : Rows v r m v.blobs.size a)
    (writes : Writes r (off p v.blobs.size i) 32 m t) : Rows v r t v.blobs.size a := by
  apply rows.keep h (writes.rows h (room h lt p) _)
  cases p <;> simp [off,start]
  omega

theorem keep_random (h : Ready r cap n) (lt : i < n)
    (writes : Writes r (off p n i) 32 m t) :
    residue t (randomSlot r).base = residue m (randomSlot r).base :=
  scalar_same (random_usable h).valid rfl fun a hit =>
    writes a ((random_usable h).inside a hit) (fun bad => random_free h lt p a ⟨hit,bad⟩)

theorem keep_cell (h : Ready r cap n) (lt : i < n) (earlier : j < n) (ne : q ≠ p ∨ j ≠ i)
    (writes : Writes r (off p n i) 32 m t) :
    residue t (cell r n j q).base = residue m (cell r n j q).base :=
  scalar_same (usable h earlier q).valid rfl fun a hit =>
    writes a ((usable h earlier q).inside a hit) (fun bad => separate h earlier lt ne a ⟨hit,bad⟩)

#print axioms base
#print axioms scalar
#print axioms room
#print axioms usable
#print axioms separate
#print axioms random_usable
#print axioms random_free
#print axioms keep_rows
#print axioms keep_random
#print axioms keep_cell

end Crypto.Kzg.VerifyBlobKzgProofBatch.Weights
