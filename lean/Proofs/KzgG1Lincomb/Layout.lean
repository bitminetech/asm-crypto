import Proofs.KzgG1Lincomb.Request
import Proofs.KzgBatchInverse.Scratch

set_option autoImplicit false
namespace Crypto.Kzg.G1Lincomb
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack flip_disjoint disjoint_part slot_aligned Scratch)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)

def available (r : Request) (f : Stack) (p : Address) := r.live p ∨ f.area.Contains p

open Crypto.HMACSHA256 (regionSlice)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.Kzg.G1Fft (pointSlot)

open Crypto.HMACSHA256 (regionSlice_subset stackRegion stackRegion_valid)

/-- This wrapper does not reserve the batch inverter's two local scalars. -/
structure FrameFit (f : Stack) : Prop where
  room : f.bytes ≤ f.top.toNat
  fits : f.saved ≤ f.caller

variable {f : Stack}

theorem FrameFit.valid (h : FrameFit f) : f.area.Valid := stackRegion_valid _ _ h.room

theorem FrameFit.extent (h : FrameFit f) (off n : Nat) (fits : off+n ≤ f.bytes) :
    (f.part off n).Valid := regionSlice_valid _ _ _ h.valid fits

theorem FrameFit.inside (h : FrameFit f) (off n : Nat) (fits : off+n ≤ f.bytes) :
    ∀ p, (f.part off n).Contains p → f.area.Contains p :=
  regionSlice_inside _ _ _ h.valid fits

theorem FrameFit.separate (h : FrameFit f) (a n b m : Nat) (order : a+n ≤ b) (fits : b+m ≤ f.bytes) :
    (f.part a n).Disjoint (f.part b m) := regionSlices_disjoint _ _ _ _ _ h.valid order fits

theorem FrameFit.subset (h : FrameFit f) (a n b m : Nat) (l : b ≤ a) (u : a+n ≤ b+m) (fits : b+m ≤ f.bytes) :
    ∀ p, (f.part a n).Contains p → (f.part b m).Contains p :=
  regionSlice_subset _ _ _ _ _ h.valid l u fits

theorem FrameFit.saved_eq (h : FrameFit f) : f.savedArea = stackRegion f.top f.saved := by
  have fit := h.fits
  unfold Stack.savedArea Stack.part Stack.area
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (Nat.sub_le ..)]
  rw [show f.bytes - (f.bytes - f.saved) = f.saved by unfold Stack.bytes; omega]
  rfl

theorem FrameFit.workspace_fits (h : FrameFit f) : f.child + (f.caller - f.saved) ≤ f.bytes := by
  unfold Stack.bytes; omega

theorem FrameFit.workspace_valid (h : FrameFit f) : f.workspace.Valid := h.extent _ _ h.workspace_fits

theorem FrameFit.workspace_saved (h : FrameFit f) : f.workspace.Disjoint f.savedArea :=
  h.separate _ _ _ _ (by have := h.fits; unfold Stack.bytes; omega) (by have := h.fits; unfold Stack.bytes; omega)

theorem FrameFit.callee_workspace (h : FrameFit f) : f.callee.Disjoint f.workspace :=
  h.separate _ _ _ _ (by omega) h.workspace_fits

structure Layout (r : Request) (f : Stack) : Prop where
  valid : r.Valid
  aligned : r.Aligned
  good : FrameFit f
  stack : f.low.toNat % 16 = 0
  apart : ∀ p, r.live p → ¬f.area.Contains p

structure Block (r : Request) (f : Stack) (a : Region) (n : Nat) : Prop where
  valid : a.Valid
  width : a.bytes = n
  aligned : a.base.toNat % 8 = 0
  readable : ∀ p, a.Contains p → available r f p
  above : a.Disjoint f.callee

structure Dest (r : Request) (f : Stack) (a : Region) (n : Nat) : Prop extends Block r f a n where
  writable : ∀ p, a.Contains p → r.writable p ∨ f.area.Contains p
  saved : a.Disjoint f.savedArea

variable {r : Request} {f : Stack} {a b : Region} {i n : Nat}

theorem Block.avoid (h : Block r f a n) (k : Scratch f b) : b.Disjoint a :=
  fun p hp => h.above p ⟨hp.2,k.inside p hp.1⟩

namespace Layout

theorem saved (h : Layout r f) : ∀ p, f.savedArea.Contains p → f.area.Contains p :=
  h.good.inside _ _ (by have := h.good.fits;unfold Stack.bytes;omega)

theorem child (h : Layout r f) : ∀ p, f.callee.Contains p → f.area.Contains p :=
  h.good.inside _ _ (by unfold Stack.bytes;omega)

theorem external (h : Layout r f) (ok : a.Valid) (w : a.bytes = n)
    (align : a.base.toNat % 8 = 0) (live : ∀ p, a.Contains p → r.live p) :
    Block r f a n :=
  ⟨ok,w,align,fun p hp => .inl (live p hp),
    fun p hit => h.apart p (live p hit.1) (h.child p hit.2)⟩


theorem write (h : Layout r f) (ok : a.Valid) (w : a.bytes = n)
    (align : a.base.toNat % 8 = 0) (live : ∀ p, a.Contains p → r.writable p) :
    Dest r f a n :=
  ⟨h.external ok w align (fun p hp => .inr (live p hp)),fun p hp => .inl (live p hp),
    fun p hit => h.apart p (.inr (live p hit.1)) (h.saved p hit.2)⟩

theorem input (h : Layout r f) (hi : i < r.n) : Block r f (pointSlot r.data i) 144 := by
  refine h.external (regionSlice_valid _ _ _ h.valid.data (by change 144*i+144 ≤ 144*r.n;omega))
    rfl ?_ (fun p hp => .inl (h.valid.point hi p hp))
  simp only [pointSlot,regionSlice,Request.data,BitVec.toNat_add,BitVec.toNat_ofNat]
  have := h.aligned.1
  omega

theorem scalar (h : Layout r f) (hi : i < r.n) : Block r f (slot r.table i) 32 :=
  h.external (regionSlice_valid _ _ _ h.valid.table (by change 32*i+32 ≤ 32*r.n;omega))
    rfl (slot_aligned _ h.aligned.2.1 _) (fun p hp => .inl (h.valid.scalar hi p hp))

theorem output (h : Layout r f) : Dest r f r.out 144 :=
  h.write h.valid.output rfl h.aligned.2.2.2.2 (fun _ hp => .inr hp)

theorem work (h : Layout r f) (d n : Nat) (align : d % 8 = 0) (fits : d+n ≤ r.size) :
    Dest r f (regionSlice r.scratch d n) n := by
  refine h.write (regionSlice_valid _ _ _ h.valid.scratch fits) rfl ?_
    (fun p hp => .inl (regionSlice_inside _ _ _ h.valid.scratch fits p hp))
  simp only [regionSlice,Request.scratch,BitVec.toNat_add,BitVec.toNat_ofNat]
  have := h.aligned.2.2.2.1
  omega

end Layout

structure Enough (r : Request) (f : Stack) : Prop extends Layout r f where
  large : required r.n ≤ r.size

namespace Enough
variable {j : Nat}
theorem converted_fit (h : Enough r f) (hi : i < r.n) :
    8 + 32*i + 32 ≤ r.scratch.bytes := by
  have := h.large
  unfold required at this
  change _ ≤ r.size
  omega

theorem space_fit (h : Enough r f) (hi : i < 258) :
    8 + 32*r.n + 144*i + 144 ≤ r.scratch.bytes := by
  have := h.large
  unfold required at this
  change _ ≤ r.size
  omega

theorem converted (h : Enough r f) (hi : i < r.n) : Dest r f (r.converted i) 32 :=
  h.work _ _ (by omega) (h.converted_fit hi)

theorem space (h : Enough r f) (hi : i < 258) : Dest r f (r.space i) 144 :=
  h.work _ _ (by omega) (h.space_fit hi)

theorem temp (h : Enough r f) : Dest r f r.temp 144 := h.space (by decide : 0 < 258)

theorem place (h : Enough r f) (hi : i < 258) : Dest r f (r.place i) 144 := by
  unfold Request.place
  split
  · exact h.output
  exact h.space hi

theorem scratch_out (h : Enough r f) (fit : i+n ≤ r.scratch.bytes) :
    (regionSlice r.scratch i n).Disjoint r.out :=
  fun p hp => h.valid.apart p ⟨regionSlice_inside _ _ _ h.valid.scratch fit p hp.1,hp.2⟩

theorem converted_out (h : Enough r f) (hi : i < r.n) : (r.converted i).Disjoint r.out :=
  h.scratch_out (h.converted_fit hi)

theorem space_out (h : Enough r f) (hi : i < 258) : (r.space i).Disjoint r.out :=
  h.scratch_out (h.space_fit hi)

theorem converted_space (h : Enough r f) (hi : i < r.n) (hj : j < 258) :
    (r.converted i).Disjoint (r.space j) :=
  regionSlices_disjoint _ _ _ _ _ h.valid.scratch (by omega) (h.space_fit hj)

theorem converted_place (h : Enough r f) (hi : i < r.n) (hj : j < 258) :
    (r.converted i).Disjoint (r.place j) := by
  unfold Request.place
  split
  · exact h.converted_out hi
  exact h.converted_space hi hj

theorem earlier (h : Enough r f) (lt : i < j) (hj : j < r.n) :
    (r.converted i).Disjoint (r.converted j) :=
  regionSlices_disjoint _ _ _ _ _ h.valid.scratch (by omega) (h.converted_fit hj)

theorem prior (h : Enough r f) (lt : i < j) (hj : j < 258) :
    (r.space i).Disjoint (r.space j) :=
  regionSlices_disjoint _ _ _ _ _ h.valid.scratch (by omega) (h.space_fit hj)

theorem temp_place (h : Enough r f) (hi : i < 258) : r.temp.Disjoint (r.place i) := by
  unfold Request.place
  split
  · exact h.space_out (by decide : 0 < 258)
  exact h.prior (by omega) hi

theorem place_place (h : Enough r f) (hi : i < 258) (hj : j < 258) (ne : i ≠ j) :
    (r.place i).Disjoint (r.place j) := by
  unfold Request.place
  by_cases zi : i = 0
  · rw [if_pos zi,if_neg (by omega)]
    exact flip_disjoint (h.space_out hj)
  rw [if_neg zi]
  split
  · exact h.space_out hi
  rcases Nat.lt_or_gt_of_ne ne with a | a
  · exact h.prior a hj
  exact flip_disjoint (h.prior a hi)

theorem converted_input (h : Enough r f) (hi : i < r.n) :
    (r.converted i).Disjoint (slot r.table i) :=
  fun p hp => h.valid.fixed p (h.valid.scalar hi p hp.2)
    (.inl (regionSlice_inside _ _ _ h.valid.scratch (h.converted_fit hi) p hp.1))

theorem temp_input (h : Enough r f) (hi : i < r.n) :
    r.temp.Disjoint (pointSlot r.data i) :=
  fun p hp => h.valid.fixed p (h.valid.point hi p hp.2)
    (.inl (regionSlice_inside _ _ _ h.valid.scratch (h.space_fit (by decide : 0 < 258)) p hp.1))

end Enough
#print axioms Enough.place_place
end Crypto.Kzg.G1Lincomb
