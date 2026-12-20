import Reference.KzgBatchResult
import Proofs.HMACSHA256.RegionSlice

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

namespace Crypto.Kzg.BatchImages.Workspace

open Crypto.Baseline (Region Address)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.BatchResult (required)

/-- Every offset below is relative to the work area after the capacity header. -/
def slot (r : Region) (off len : Nat) := regionSlice r (8 + off) len

structure Usable (r : Region) (off len : Nat) : Prop where
  valid : (slot r off len).Valid
  aligned : (slot r off len).base.toNat % 8 = 0
  inside : ∀ a, (slot r off len).Contains a → r.Contains a
  header : (regionSlice r 0 8).Disjoint (slot r off len)

/-- The accessible extent comes from the caller. Only after checking the
declared capacity can the wrapper use its variable-sized arrays. -/
structure Ready (r : Region) (capacity n : Nat) : Prop where
  valid : r.Valid
  aligned : r.base.toNat % 8 = 0
  accessible : capacity ≤ r.bytes
  enough : required n ≤ capacity

variable {r : Region} {n capacity : Nat}

theorem Ready.space (h : Ready r capacity n) : 2097152 + 8192*n ≤ r.bytes :=
  Nat.le_trans h.enough h.accessible

theorem Ready.usable (h : Ready r capacity n) (off len : Nat)
    (align : off % 8 = 0) (fits : 8 + off + len ≤ r.bytes) : Usable r off len := by
  refine ⟨regionSlice_valid r _ _ h.valid fits, ?_, regionSlice_inside r _ _ h.valid fits,
    regionSlices_disjoint r _ _ _ _ h.valid (by omega) fits⟩
  have base := h.aligned
  simp only [slot, regionSlice, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Ready.separate (h : Ready r capacity n) {a al b bl : Nat}
    (ordered : a + al ≤ b) (fits : 8 + b + bl ≤ r.bytes) :
    (slot r a al).Disjoint (slot r b bl) :=
  regionSlices_disjoint r _ _ _ _ h.valid (by omega) fits

/-- The lincomb macro writes a count followed by a work buffer with its own
size header. Include both headers in the extent. -/
def msm (k : Nat) := 8 + (37160 + 32*k)

def blobData (n : Nat) := 532480 + 2*(144*n) + 4*(32*n) + 144*n

def blobMsm (n : Nat) := blobData n + (24 + 32 + 160*n + 32)

def cellData (n : Nat) := 278528 + 2*(8*n) + 2*(144*n) + 2048*n + 4*(32*n)

def cellMsm (n : Nat) := cellData n + (112 + 2160*n)

theorem blob_extents (h : Ready r capacity n) :
    Usable r (blobData n) (24 + 32 + 160*n + 32) ∧
    Usable r (blobMsm n) (msm n) ∧
    (slot r (blobData n) (24 + 32 + 160*n + 32)).Disjoint (slot r (blobMsm n) (msm n)) := by
  have := h.space
  unfold blobMsm blobData msm
  exact ⟨h.usable _ _ (by omega) (by omega), h.usable _ _ (by omega) (by omega),
    h.separate (by omega) (by omega)⟩

/-- m is the number of distinct commitments. The work slot is reused for
linear combinations of m, n and 64 terms, including when n is zero. -/
theorem cell_extents (h : Ready r capacity n) {m k : Nat}
    (distinct : m ≤ n) (terms : k = m ∨ k = n ∨ k = 64) :
    Usable r (cellData n) (112 + 48*m + 2112*n) ∧
    Usable r (cellMsm n) (msm k) ∧
    (slot r (cellData n) (112 + 48*m + 2112*n)).Disjoint (slot r (cellMsm n) (msm k)) := by
  have := h.space
  unfold cellMsm cellData msm
  exact ⟨h.usable _ _ (by omega) (by omega), h.usable _ _ (by omega) (by omega),
    h.separate (by omega) (by omega)⟩

/-- The first pair occupies bytes 8..439 of the pairs buffer. The two
temporary G1 destinations fit in the second G2 slot and are dead when the
wrapper writes the second G2 point. -/
def g1 (r : Region) (off : Nat) := slot r off 144

theorem cell_pairing (h : Ready r capacity n) :
    Usable r (268992 + 584) 144 ∧ Usable r (268992 + 728) 144 ∧
    (g1 r 268704).Disjoint (g1 r (268992 + 584)) ∧
    (g1 r 268560).Disjoint (g1 r (268992 + 728)) ∧
    (g1 r (268992 + 584)).Disjoint (g1 r (268992 + 728)) ∧
    (g1 r (268992 + 440)).Disjoint (g1 r (268992 + 728)) ∧
    (g1 r 268848).Disjoint (g1 r (268992 + 440)) ∧
    (slot r 268992 584).Disjoint (slot r (268992 + 584) 288) ∧
    (slot r (268992 + 584) 288).Disjoint (slot r 269864 4608) := by
  have := h.space
  unfold g1
  repeat' apply And.intro
  all_goals first | exact h.usable _ _ (by decide) (by omega) | exact h.separate (by decide) (by omega)

theorem recovery_extents (h : Ready r capacity 0) :
    Usable r 262144 131072 ∧ Usable r 524288 720896 ∧
    (slot r 262144 131072).Disjoint (slot r 524288 720896) ∧
    Usable r 1582112 32 := by
  have := h.space
  exact ⟨h.usable _ _ (by decide) (by omega), h.usable _ _ (by decide) (by omega),
    h.separate (by decide) (by omega), h.usable _ _ (by decide) (by omega)⟩

#print axioms blob_extents
#print axioms cell_extents
#print axioms cell_pairing
#print axioms recovery_extents

end Crypto.Kzg.BatchImages.Workspace
