import Proofs.KzgRecoverCellsAndKzgProofs.GapScan
import Proofs.KzgRecoverCellsAndKzgProofs.Extension

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Gap
open Crypto.Baseline (Address)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyBlobKzgProofBatch.StackSlots (same other Preserved)
open Arena (area Impact usable)
open Pipeline (gaps)
open Table (Room)

def address (l : Layout) (v : Input) (j : Nat) :=
  (area l v .missing).base + BitVec.ofNat 64 (8 * j)

def Stores (l : Layout) (v : Input) (xs : Array Nat) (m : Arm64.Memory) :=
  ∀ i, ∀ h : i < xs.size, m.read64 (address l v i) = BitVec.ofNat 64 xs[i]

variable {l : Layout} {v : Input} {k : Stack} {i j : Nat} {m : Arm64.Memory} {xs : Array Nat}

theorem empty (l : Layout) (v : Input) (m : Arm64.Memory) : Stores l v (gaps v 0) m := by
  rw [Pipeline.gapsZero]
  simp [Stores]

theorem write (r : Room l v k) (lt : j < 128) (x : Address) :
    Impact l v k .missing m (m.write64 (address l v j) x) := by
  let p := (area l v .missing).base
  have idle : Preserved p 1024 m m := fun _ _ => rfl
  have h := idle.write (BitVec.ofNat 64 (8 * j)) x (by rw [BitVec.toNat_ofNat]; omega)
  exact ⟨fun q _ _ away => h.outside (usable r.space.valid r.ready .missing).valid q away⟩

theorem Stores.before (h : Stores l v xs m) (lt : xs.size ≤ j) (hi : j < 128) (x : Address) :
    Stores l v xs (m.write64 (address l v j) x) := by
  intro i valid
  unfold address
  rw [other]
  · exact h i valid
  · intro d
    rw [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega

theorem Stores.add (h : Stores l v xs m) (lt : xs.size < 64) (i : Nat) :
    Stores l v (xs.push i) (m.write64 (address l v xs.size) (BitVec.ofNat 64 i)) := by
  intro j valid
  rw [Array.getElem_push]
  split
  · next hj => exact h.before (Nat.le_refl _) (by omega) _ j hj
  · next hj =>
    have eq : j = xs.size := by rw [Array.size_push] at valid; omega
    rw [eq,same]

theorem store (h : Stores l v (gaps v i) m) (r : Room l v k)
    (lt : i < 128) (miss : present v i 0 = false) :
    let n := m.write64 (address l v (gaps v i).size) (BitVec.ofNat 64 i)
    Impact l v k .missing m n ∧ Stores l v (gaps v (i+1)) n := by
  have size := room r.ready lt miss
  rw [append miss]
  exact ⟨write r (by omega) _,h.add size i⟩

#print axioms empty
#print axioms write
#print axioms Stores.before
#print axioms Stores.add
#print axioms store
end Crypto.Kzg.RecoverCellsAndKzgProofs.Gap
