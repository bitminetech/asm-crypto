import Proofs.KzgVerifyBlobKzgProofBatch.LinearFrame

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

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Kzg.BatchImages.Workspace (blobData blobMsm)

def headAddress (r : Region) (n : Nat) := (slot r (blobMsm n) 16).base
def headers (count : Address) : Nat → Address
  | 0 => count
  | _ => 37160#64 + (count <<< 5)
def fill (r : Region) (n : Nat) (m : Arm64.Memory) :=
  writeWords m (headAddress r n) (headers (BitVec.ofNat 64 n)) 2

theorem store_headers (r : Region) (n : Nat) (m : Arm64.Memory) :
    (m.write64 (headAddress r n) (BitVec.ofNat 64 n)).write64
      (headAddress r n + 8#64) (37160#64 + (BitVec.ofNat 64 n <<< 5)) = fill r n m := by
  simp [fill,headers,writeWords]

theorem work_address (r : Region) (n : Nat) (l : Linear) :
    headAddress r n + 8#64 = (l.request r n).work := by
  change r.base + BitVec.ofNat 64 (8+blobMsm n) + 8#64 = r.base + BitVec.ofNat 64 (8+(blobMsm n+8))
  rw [BitVec.add_assoc,← Nat.add_assoc,BitVec.ofNat_add (8 + blobMsm n) 8]

variable {l : Linear} {r : Region} {n cap : Nat} {m t : Arm64.Memory}

theorem Header.filled (r : Region) (n : Nat) (m : Arm64.Memory) : Header r n (fill r n m) := by
  have get (i : Nat) (lt : i < 2) :=
    writeWords_word m (headAddress r n) (headers (BitVec.ofNat 64 n)) 2 i lt (by decide)
  have count := get 0 (by decide)
  simp only [Nat.mul_zero,BitVec.add_zero] at count
  refine ⟨count,?_⟩
  rw [← work_address]
  refine (get 1 (by decide)).trans ?_
  change 37160#64 + (BitVec.ofNat 64 n <<< 5) = _
  rw [BitVec.ofNat_add,BitVec.ofNat_mul]
  bv_omega

theorem header_range (ready : Ready r cap n) : Usable r (blobMsm n) 16 := by
  have := ready.space
  apply ready.usable <;> unfold blobMsm blobData <;> omega

theorem Header.keep (h : Header r n m) (ready : Ready r cap n)
    (same : ∀ q, r.Contains q → t.cells q = m.cells q) : Header r n t := by
  have ok := header_range ready
  refine ⟨(read64_eq_of_cells _ ?_).trans h.count,(read64_eq_of_cells _ ?_).trans h.size⟩
  · intro i
    exact same _ (ok.inside _ (caller_region_contains_offset _ ok.valid i.val (by change i.val < 16;have := i.isLt;omega)))
  · rw [← work_address]
    intro i
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact same _ (ok.inside _ (caller_region_contains_offset _ ok.valid (8 + i.val)
      (by change 8 + i.val < 16;have := i.isLt;omega)))

theorem prepare (l : Linear) (ready : Ready r cap n)
    (same : ∀ q, r.Contains q → t.cells q = (fill r n m).cells q) :
    Header r n t ∧ Frame l r n m t := by
  have ok := header_range ready
  have writes : Writes r (blobMsm n) 16 m (fill r n m) := fun q _ away =>
    writeWords_outside _ _ _ _ _ (caller_outside_delta _ ok.valid q away)
  refine ⟨(Header.filled r n m).keep ready same,?_⟩
  have fit : 8 + blobMsm n + 16 ≤ r.bytes := by have := ready.space;unfold blobMsm blobData;omega
  intro x len region before _ q hit
  exact (same q (region.inside q hit)).trans (writes.before ready fit before q hit)

#print axioms store_headers
#print axioms work_address
#print axioms Header.filled
#print axioms header_range
#print axioms Header.keep
#print axioms prepare

end Crypto.Kzg.VerifyBlobKzgProofBatch.Weights
