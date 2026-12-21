import Proofs.KzgVerifyCellKzgProofBatch.LinearProofs
import Proofs.KzgRootsOfUnity.Output
import Proofs.KzgBitReversal.Layout

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Shifts
open Crypto.Baseline (Address)
open Crypto.KzgBitReversal (Index reversed address entries)
open BatchInverse (residue)
open Arm64 (Memory)

def Permuted (p : Address) (m t : Memory) : Prop :=
  entries (bits := 13) (stride := 32) p t.read8 =
    Crypto.KzgBitReversal.reference (entries p m.read8)

private theorem word {p q : Address} {m t : Memory}
    (bytes : ∀ j < 32, t.read8 (p + BitVec.ofNat 64 j) = m.read8 (q + BitVec.ofNat 64 j))
    (k : Nat) (inside : k + 8 ≤ 32) :
    t.read64 (p + BitVec.ofNat 64 k) = m.read64 (q + BitVec.ofNat 64 k) := by
  simp only [Memory.read64,BitVec.add_assoc]
  have part (j : Nat) (hj : j < 8) :
      t.read8 (p + (BitVec.ofNat 64 k + BitVec.ofNat 64 j)) =
      m.read8 (q + (BitVec.ofNat 64 k + BitVec.ofNat 64 j)) := by
    rw [← BitVec.ofNat_add]; exact bytes _ (by omega)
  rw [part 0 (by decide),part 1 (by decide),part 2 (by decide),part 3 (by decide),
    part 4 (by decide),part 5 (by decide),part 6 (by decide),part 7 (by decide)]

theorem Permuted.read {p : Address} {m t : Memory} (h : Permuted p m t) (i : Index 13) :
    residue t (RootsOfUnity.element p i.val).base =
    residue m (RootsOfUnity.element p (reversed 13 i).val).base := by
  have bytes (j : Nat) (bound : j < 32) :
      t.read8 ((RootsOfUnity.element p i.val).base + BitVec.ofNat 64 j) =
        m.read8 ((RootsOfUnity.element p (reversed 13 i).val).base + BitVec.ofNat 64 j) := by
    have eq := congrFun (congrFun h i) ⟨j,bound⟩
    change t.read8 (address p i (⟨j,bound⟩ : Fin 32)) =
      m.read8 (address p (reversed 13 i) (⟨j,bound⟩ : Fin 32)) at eq
    simp only [address,Crypto.KzgBitReversal.offset,BitVec.ofNat_add,← BitVec.add_assoc,
      Nat.mul_comm _ 32] at eq
    exact eq
  have lo := word bytes 0 (by decide)
  simp only [BitVec.add_zero] at lo
  unfold residue Crypto.P256.ModAdd.ARM64.readLimbs
  rw [lo,word bytes 8 (by decide),word bytes 16 (by decide),word bytes 24 (by decide)]

#print axioms Permuted.read
end Crypto.Kzg.VerifyCellKzgProofBatch.Shifts
