import Proofs.KzgExtendedCells.Buffers
import Proofs.ARM64.ImportedZeroPad
import Proofs.ARM64.ImportedCallerEntry
import Proofs.HMACSHA256.ARM64Memory

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Crypto.Kzg.ExtendedCells
open Crypto.Baseline (Region Address)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)

def storePair (src dst : Region) (u : Arm64.Memory) (i : Nat) :=
  (u.write64 (limb dst i) (u.read64 (limb src i))).write64 (limb dst (16384 + i)) 0

variable {src dst : Region} {m u : Arm64.Memory} {i j : Nat} {rev : Bool}

theorem limb_byte (v : dst.Valid) (h : 8 * i + 8 ≤ dst.bytes) (k : Fin 8) :
    dst.Contains (limb dst i + BitVec.ofNat 64 k.val) := by
  rw [limb,BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ v _ (by omega)

private theorem away (v : dst.Valid) (h : 8 * i + 8 ≤ dst.bytes) (p : Address) (off : ¬dst.Contains p) :
    8 ≤ (p - limb dst i).toNat :=
  caller_outside_delta _ (regionSlice_valid dst (8 * i) 8 v h) p
    (fun q => off (regionSlice_inside _ _ _ v h p q))

theorem storePair.outside (v : dst.Valid) (size : dst.bytes = 262144) (hi : i < 16384)
    (p : Address) (off : ¬dst.Contains p) : (storePair src dst u i).cells p = u.cells p := by
  rw [storePair,write64_cells_outside _ _ p _ (away v (i := 16384 + i) (by omega) p off),
    write64_cells_outside _ _ p _ (away v (i := i) (by omega) p off)]

private theorem read_other (v : dst.Valid) (size : dst.bytes = 262144) (hi : i < 32768)
    (hj : j < 32768) (ne : i ≠ j) (u : Arm64.Memory) (w : Address) :
    (u.write64 (limb dst i) w).read64 (limb dst j) = u.read64 (limb dst j) := by
  apply read64_eq_of_cells
  intro k
  have hit : (regionSlice dst (8 * j) 8).Contains (limb dst j + BitVec.ofNat 64 k.val) :=
    caller_region_contains_offset _ (regionSlice_valid _ _ _ v (by omega)) _ k.isLt
  apply write64_cells_outside
  apply caller_outside_delta _ (regionSlice_valid dst (8 * i) 8 v (by omega))
  intro same
  rcases Nat.lt_or_gt_of_ne ne with l | g
  · exact regionSlices_disjoint dst (8 * i) 8 (8 * j) 8 v (by omega) (by omega) _ ⟨same,hit⟩
  · exact regionSlices_disjoint dst (8 * j) 8 (8 * i) 8 v (by omega) (by omega) _ ⟨hit,same⟩

private theorem read_written (m : Arm64.Memory) (p w : Address) : (m.write64 p w).read64 p = w := by
  simpa only [writeWords,Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using
    writeWords_word m p (fun _ => w) 1 0 (by decide) (by decide)

theorem current_lt (rev : Bool) (h : i < 16384) : current rev i < 16384 := by
  unfold current
  split <;> omega

theorem Padding.store (h : Padding src dst m u rev i) (v : dst.Valid) (size : dst.bytes = 262144)
    (hi : i < 16384) (read : u.read64 (limb src (current rev i)) = m.read64 (limb src (current rev i))) :
    Padding src dst m (storePair src dst u (current rev i)) rev (i+1) := by
  have lt := current_lt rev hi
  apply h.advance hi
  · unfold Copied storePair
    rw [read_other v size (i := 16384 + current rev i) (by omega) (j := current rev i) (by omega) (by omega),read_written,read_written,read]
    exact ⟨rfl,rfl⟩
  · intro j hj a b
    rw [storePair,read_other v size (by omega) hj b.symm,read_other v size (i := current rev i) (by omega) hj a.symm]

theorem limb_next (r : Region) (i : Nat) : limb r i + 8 = limb r (i+1) := by
  simp only [limb,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem limb_upper (r : Region) (i : Nat) : limb r i + 131072 = limb r (16384 + i) := by
  rw [Nat.add_comm 16384]
  simp only [limb,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem count_dec {n i : Nat} (hi : i < n) :
    BitVec.ofNat 64 (n - i) - 1 = BitVec.ofNat 64 (n - (i+1)) := by
  rw [show n - i = n - (i+1)+1 by omega,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem count_end {n i : Nat} (fit : n < 2^64) :
    BitVec.ofNat 64 (n - i) = 0 ↔ n ≤ i := by
  rw [←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  change n - i = 0 ↔ _
  omega

end Crypto.Kzg.ExtendedCells
