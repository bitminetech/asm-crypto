import Proofs.BlsHashToG2.Decision

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 850000

namespace Crypto.BlsHashToG2

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.BlsXmd.ARM64 (Same)

open Crypto.BlsHashToG2Point (savedAt Retained)

def area (top : Address) (own : Nat) : Region := ⟨savedAt top own,192⟩

structure Area (l : Layout) (top : Address) (depth saved own gap child : Nat) : Prop where
  room : Space l top depth
  fits : l.fits
  front : 192 + saved ≤ own
  bound : own + gap + child ≤ depth

namespace Area

variable {l : Layout} {top p : Address} {depth saved own gap child : Nat}
  {m n o : Arm64.Memory} (h : Area l top depth saved own gap child)
include h

theorem valid : (area top own).Valid := by
  have v := h.room.smaller (by have := h.bound;omega : own ≤ depth)
  have := h.front
  change (savedAt top own).toNat + own ≤ 2^64 at v
  change (savedAt top own).toNat + 192 ≤ 2^64
  omega

theorem inside (hit : (area top own).Contains p) :
    (stackRegion top own).Contains p := by
  have := h.front
  change (savedAt top own).toNat ≤ p.toNat ∧ p.toNat < (savedAt top own).toNat + 192 at hit
  change (savedAt top own).toNat ≤ p.toNat ∧ p.toNat < (savedAt top own).toNat + own
  omega

theorem above : (area top own).Disjoint (stackRegion top saved) := by
  have v := h.room.available
  have := h.front
  have := h.bound
  have a := Crypto.HMACSHA256.frame_base_end top own (by omega)
  have b := Crypto.HMACSHA256.frame_base_end top saved (by omega)
  intro q hit
  change ((top - BitVec.ofNat 64 own).toNat ≤ q.toNat ∧ q.toNat <
    (top - BitVec.ofNat 64 own).toNat + 192) ∧
    ((top - BitVec.ofNat 64 saved).toNat ≤ q.toNat ∧ q.toNat <
    (top - BitVec.ofNat 64 saved).toNat + saved) at hit
  omega

theorem available : child ≤ (savedAt top (own+gap)).toNat := by
  have := h.bound
  have := h.room.available
  have k := Crypto.HMACSHA256.frame_base_end top (own+gap) (by omega)
  unfold savedAt
  omega

theorem below (hit : (stackRegion (savedAt top (own+gap)) child).Contains p) :
    (stackRegion top depth).Contains p := h.room.below h.bound hit

theorem away (hit : (stackRegion top own).Contains p) :
    ¬(stackRegion (savedAt top (own+gap)) child).Contains p := by
  have b := h.bound
  exact fun z => h.room.slots h.bound p
    ⟨(h.room.narrow (by omega : own+gap ≤ depth)).sub (by omega) hit,z⟩

theorem input_output : (pointRegion l.temp).Disjoint (area top own) := by
  intro q hit
  have := h.bound
  exact h.room.scratch q ⟨h.room.sub (by omega) (h.inside hit.2),
    h.room.valid.inside q (h.room.valid.temp_inside h.fits q hit.1)⟩

theorem input_stack : (pointRegion l.temp).Disjoint (stackRegion (savedAt top (own+gap)) child) :=
  fun q hit => h.room.scratch q ⟨h.below hit.2,
    h.room.valid.inside q (h.room.valid.temp_inside h.fits q hit.1)⟩

theorem output_stack : (area top own).Disjoint (stackRegion (savedAt top (own+gap)) child) :=
  fun _ hit => h.away (h.inside hit.1) hit.2

theorem affine_effect (r : Retained n o)
    (f : ∀ q, ¬(area top own).Contains q →
      ¬(stackRegion (savedAt top (own+gap)) child).Contains q → o.cells q = n.cells q)
    (e : Hashed l top depth m n) :
    Hashed l top depth m o ∧ Same n o (stackRegion top saved) := by
  have := h.bound
  have := h.front
  refine ⟨⟨e.access.trans r,fun q w st => (f q ?_ ?_).trans (e.frame q w st)⟩,?_⟩
  · exact fun hit => st (h.room.sub (by omega) (h.inside hit))
  · exact fun hit => st (h.below hit)
  · intro q hit
    exact f q (fun a => h.above q ⟨a,hit⟩)
      (h.away ((h.room.narrow (by omega : own ≤ depth)).sub (by omega) hit))

end Area

#print axioms Area.valid
#print axioms Area.inside
#print axioms Area.above
#print axioms Area.available
#print axioms Area.below
#print axioms Area.away
#print axioms Area.input_output
#print axioms Area.input_stack
#print axioms Area.output_stack
#print axioms Area.affine_effect

end Crypto.BlsHashToG2
