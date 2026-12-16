import Proofs.KzgExtendedCells.Cells
import Proofs.KzgExtendedCells.Padding

set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Crypto.Kzg.ExtendedCells

open Crypto.Baseline (Region Address)
open Crypto.Kzg.Fft (cells Represents Canonical)
open Crypto.Kzg.BatchInverse (slot residue scalar_same)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Base.ByteOrder (toLE)

variable {a b : Region} {m u t : Arm64.Memory} {i n : Nat} {x : Vector Fr 8192}

theorem slot_valid (v : a.Valid) (size : a.bytes = 262144) (hi : i < 8192) :
    (slot a i).Valid := regionSlice_valid _ _ _ v (by omega)

theorem slot_inside (v : a.Valid) (size : a.bytes = 262144) (hi : i < 8192) :
    ∀ p, (slot a i).Contains p → a.Contains p := regionSlice_inside _ _ _ v (by omega)

theorem slot_aligned (v : a.Valid) (size : a.bytes = 262144) (al : a.base.toNat % 8 = 0)
    (hi : i < 8192) : (slot a i).base.toNat % 8 = 0 := by
  change (a.base + BitVec.ofNat 64 (32 * i)).toNat % 8 = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold Region.Valid at v
  omega

theorem same_slot (v : a.Valid) (size : a.bytes = 262144) (hi : i < 8192)
    (keep : ∀ p, (slot a i).Contains p → t.cells p = m.cells p) :
    cells a t i = cells a m i := scalar_same (slot_valid v size hi) rfl keep

theorem same_array (v : a.Valid) (size : a.bytes = 262144) (data : Represents (cells a m) x)
    (keep : ∀ p, a.Contains p → t.cells p = m.cells p) : Represents (cells a t) x := by
  intro j hj
  exact (same_slot v size hj (fun p h => keep p (slot_inside v size hj p h))).trans (data j hj)

theorem canonical_array (data : Represents (cells a m) x) : Canonical a m 8192 :=
  fun j h => (data j h).trans_lt (encoded_canonical _)

theorem Written.keep (v : a.Valid) (size : a.bytes = 262144) (w : Written a m x n)
    (keep : ∀ p, a.Contains p → t.cells p = m.cells p) : Written a t x n := by
  intro j lt hj
  rw [← serialized, ← w j lt hj, ← serialized]
  exact congrArg (toLE 32) (same_slot v size hj (m := m) (t := t)
    (fun p h => keep p (slot_inside v size hj p h)))

theorem Written.advance (v : b.Valid) (size : b.bytes = 262144) (w : Written b m x i)
    (hi : i < 8192) (data : Represents (cells a m) x)
    (write : toLE 32 (cells b t i) = FrToBytes.referenceBytes (toLE 32 (cells a m i)))
    (keep : ∀ p, b.Contains p → ¬(slot b i).Contains p → t.cells p = m.cells p) :
    Written b t x (i+1) := by
  intro j hj fit
  by_cases eq : j = i
  · subst j
    exact encode_correct (data i hi) write
  have separate : (slot b j).Disjoint (slot b i) :=
    regionSlices_disjoint _ _ _ _ _ v (by omega) (by omega)
  have same := same_slot v size fit (m := m) (t := t) (fun p hp =>
    keep p (slot_inside v size fit p hp) (fun hit => separate p ⟨hp,hit⟩))
  rw [← serialized, ← w j (by omega) fit, ← serialized]
  exact congrArg (toLE 32) same

#print axioms Written.advance
end Crypto.Kzg.ExtendedCells
