import Proofs.KzgExtendedCells.Reference

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Crypto.Kzg.ExtendedCells
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Kzg.BatchInverse (residue slot)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def limb (r : Region) (j : Nat) : Address := r.base + BitVec.ofNat 64 (8*j)

def Copied (src dst : Region) (m u : Arm64.Memory) (j : Nat) :=
  u.read64 (limb dst j) = m.read64 (limb src j) ∧ u.read64 (limb dst (16384+j)) = 0

def Padding (src dst : Region) (m u : Arm64.Memory) (reverse : Bool) (i : Nat) :=
  ∀ j, j < 16384 → (if reverse then 16384 - i ≤ j else j < i) → Copied src dst m u j

variable {src dst : Region} {m u t : Arm64.Memory} {rev : Bool} {i j : Nat}

theorem Padding.start : Padding src dst m u rev 0 := by
  intro j hj h
  split at h <;> omega

def current (rev : Bool) (i : Nat) := if rev then 16384 - (i+1) else i

theorem Padding.advance (h : Padding src dst m u rev i) (hi : i < 16384)
    (write : Copied src dst m t (current rev i))
    (keep : ∀ j, j < 32768 → j ≠ current rev i → j ≠ 16384 + current rev i →
      t.read64 (limb dst j) = u.read64 (limb dst j)) :
    Padding src dst m t rev (i+1) := by
  have bound : current rev i < 16384 := by unfold current;split <;> omega
  intro j hj hit
  by_cases eq : j = current rev i
  · exact eq.symm ▸ write
  have prior := h j hj (by unfold current at eq;cases rev <;> simp at hit eq ⊢ <;> omega)
  unfold Copied
  rw [keep j (by omega) eq (by omega),keep (16384+j) (by omega) (by omega) (by omega)]
  exact prior

private theorem block (m : Arm64.Memory) (r : Region) (i : Nat) :
    cells r m i = Crypto.P256.ModAdd.Words.value
      ⟨m.read64 (limb r (4 * i)), m.read64 (limb r (4 * i+1)),
       m.read64 (limb r (4 * i+2)), m.read64 (limb r (4 * i+3))⟩ := by
  simp only [cells,residue,readLimbs,slot,regionSlice,limb,Nat.mul_add,← Nat.mul_assoc,
    Nat.reduceMul,BitVec.ofNat_add,BitVec.add_assoc]

theorem Padding.finish {x : Vector Fr 4096} (h : Padding src dst m u rev 16384)
    (data : Represents (cells src m) x) :
    Represents (cells dst u) (padded x) := by
  have all (j : Nat) (hj : j < 16384) := h j hj (by split <;> omega)
  intro i hi
  change i < 8192 at hi
  rw [padded_read]
  split
  · rename_i lt
    rw [← data _ lt,block,block,(all (4 * i) (by omega)).1,(all (4 * i+1) (by omega)).1,
      (all (4 * i+2) (by omega)).1,(all (4 * i+3) (by omega)).1]
  · rename_i ge
    have zero (j : Nat) (lo : 16384 ≤ j) (up : j < 32768) : u.read64 (limb dst j) = 0 := by
      simpa only [Nat.add_sub_of_le lo] using (all (j-16384) (by omega)).2
    rw [block,zero (4 * i) (by omega) (by omega),zero (4 * i+1) (by omega) (by omega),
      zero (4 * i+2) (by omega) (by omega),zero (4 * i+3) (by omega) (by omega)]
    rfl

#print axioms Padding.finish
end Crypto.Kzg.ExtendedCells
