import Proofs.KzgVerifyBlobKzgProofBatch.Weighted

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Differences

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot Ready Usable)
open Crypto.Kzg.BatchInverse (residue scalar_same)
open Crypto.Kzg.FrInverse (encode encodeValue)
open Crypto.Kzg.FrSub (ScalarBytes)
open Transcript (randomSlot randomValue Randomized Writes)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computePowers size_computePowers)

open EthLib.Cryptography.Bls (G1)
open Crypto.Kzg.G1Fft (HasPoint pointSlot same_point)
open Crypto.Kzg.BatchImages.Workspace (blobMsm blobData)
open Weights (Weighted Output Inputs Powers Header)

def cm (n i : Nat) := 532480 + 416*n + 144 * i
def dest (r : Region) (n i : Nat) := slot r (cm n i) 144
def scalar (r : Region) := slot r 524320 32
def tmp (r : Region) := slot r 524784 144
def neg (r : Region) := slot r 524784 32
def multiple (r : Region) := slot r 524928 144

variable {r : Region} {cap n i j : Nat} {m t u : Arm64.Memory}

theorem destination (ready : Ready r cap n) (lt : i < n) :
    Usable r (cm n i) 144 := by
  have := ready.space
  apply ready.usable <;> unfold cm <;> omega

theorem points (r : Region) (n i : Nat) :
    pointSlot (Linear.differences.request r n).data i = dest r n i := by
  change (⟨r.base + BitVec.ofNat 64 (8+(532480 + 416*n)) + BitVec.ofNat 64 (144 * i),144⟩ : Region) =
    ⟨r.base + BitVec.ofNat 64 (8+(532480 + 416*n + 144 * i)),144⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc 8]

def Safe (n i x len : Nat) :=
  (524352 ≤ x ∧ x+len ≤ 524640) ∨ (532480 ≤ x ∧ x+len ≤ cm n i)

def Frame (r : Region) (n i : Nat) (m t : Arm64.Memory) :=
  ∀ x len, Usable r x len → Safe n i x len →
    ∀ q, (slot r x len).Contains q → t.cells q = m.cells q

theorem Frame.trans (h : Frame r n i m t) (g : Frame r n i t u) : Frame r n i m u :=
  fun x len ok safe q hit => (g x len ok safe q hit).trans (h x len ok safe q hit)

theorem Frame.same (same : ∀ q, r.Contains q → t.cells q = m.cells q) : Frame r n i m t :=
  fun _ _ ok _ q hit => same q (ok.inside q hit)

theorem Frame.from_write {x len : Nat} (ready : Ready r cap n) (le : i ≤ n)
    (fits : 8+x+len ≤ r.bytes)
    (location : x+len ≤ 524352 ∨ (524784 ≤ x ∧ x+len ≤ 532480) ∨ cm n i ≤ x)
    (keep : ∀ q, r.Contains q → ¬(slot r x len).Contains q → t.cells q = m.cells q) :
    Frame r n i m t := by
  intro y size ok safe q hit
  apply keep q (ok.inside q hit)
  intro bad
  have order : y + size ≤ x ∨ x + len ≤ y := by
    unfold Safe cm at safe
    unfold cm at location
    omega
  rcases order with h | h
  · exact ready.separate h fits q ⟨hit,bad⟩
  · have upper : 8+y+size ≤ r.bytes := by
      have room := ready.space
      unfold Safe cm at safe
      omega
    exact ready.separate h upper q ⟨bad,hit⟩


theorem Frame.from_linear (h : Weights.Frame .differences r n m t) (bound : i ≤ n) :
    Frame r n i m t := by
  intro x len ok safe
  apply h _ _ ok
  · unfold Safe cm at safe
    unfold blobMsm blobData
    omega
  · unfold Safe cm at safe
    simp only [Linear.result]
    omega

#print axioms Frame.from_linear
#print axioms destination
#print axioms points
#print axioms Frame.trans
#print axioms Frame.same
#print axioms Frame.from_write

end Crypto.Kzg.VerifyBlobKzgProofBatch.Differences
