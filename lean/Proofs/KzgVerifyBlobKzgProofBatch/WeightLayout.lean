import Proofs.KzgVerifyBlobKzgProofBatch.ProductProgress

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

def array (r : Region) (n : Nat) (p : Bool) := slot r (start p n) (32*n)
def zs (r : Region) (n : Nat) := slot r (532480+288*n) (32*n)
def left (r : Region) (n i : Nat) (p : Bool) :=
  if p then Column.zs.cell r n i else cell r n (i-1) false
def right (r : Region) (n i : Nat) (p : Bool) :=
  if p then cell r n i false else randomSlot r

variable {r : Region} {n i cap : Nat} {p : Bool}

theorem shifted (r : Region) (n i : Nat) (p : Bool) :
    (array r n p).base + (BitVec.ofNat 64 i <<< 5) = (cell r n i p).base := by
  rw [← base,BitVec.ofNat_mul]
  unfold array
  bv_omega

theorem previous (r : Region) (n : Nat) (pos : 0 < i) :
    (cell r n i false).base - 32#64 = (left r n i false).base := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  simp only [left,Bool.false_eq_true,if_false,Nat.succ_sub_one,← base,Nat.mul_succ,BitVec.ofNat_add]
  bv_omega

theorem z_input (r : Region) (n i : Nat) :
    (zs r n).base + (BitVec.ofNat 64 i <<< 5) = (left r n i true).base := by
  exact (BlobRow.scalar_base ⟨r,r,0,n,i⟩ (532480+288*n))

theorem operands (h : Ready r cap n) (lt : i < n) (pos : p = false → 0 < i) :
    (left r n i p).Valid ∧ (right r n i p).Valid ∧
    (left r n i p).Disjoint (cell r n i p) ∧ (right r n i p).Disjoint (cell r n i p) := by
  cases p
  · have earlier : i-1 < i := by have := pos rfl;omega
    exact ⟨(usable h (earlier.trans lt) false).valid,(random_usable h).valid,
      separate h (earlier.trans lt) lt (.inr earlier.ne),random_free h lt false⟩
  · refine ⟨(Column.usable h lt .zs).valid,(usable h lt false).valid,?_,
      separate h lt lt (.inl (by decide))⟩
    exact h.separate (a := 532480+288*n+32 * i) (al := 32)
      (by simp [off,start];omega) (room h lt true)

theorem inside (h : Ready r cap n) (lt : i < n) (p : Bool) (q : Address) :
    (left r n i p).Contains q ∨ (right r n i p).Contains q ∨ (cell r n i p).Contains q →
      r.Contains q := by
  rintro (a | b | c)
  · cases p
    · exact (usable h (show i-1 < n by omega) false).inside q a
    · exact (Column.usable h lt .zs).inside q a
  · cases p
    · exact (random_usable h).inside q b
    · exact (usable h lt false).inside q b
  · exact (usable h lt p).inside q c

#print axioms shifted
#print axioms previous
#print axioms z_input
#print axioms operands
#print axioms inside

end Crypto.Kzg.VerifyBlobKzgProofBatch.Weights
