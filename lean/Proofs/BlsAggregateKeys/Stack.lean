import Proofs.HMACSHA256.RegionSlice

namespace Crypto.BlsAggregateKeys

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  regionSlice_subset stackRegion stackRegion_valid)

structure Stack where
  top : Address
  caller : Nat
  child : Nat
  saved : Nat

namespace Stack

def bytes (f : Stack) := f.caller + f.child
def low (f : Stack) := f.top - BitVec.ofNat 64 f.caller
def area (f : Stack) := stackRegion f.top f.bytes
def part (f : Stack) (off n : Nat) := regionSlice f.area off n
def savedArea (f : Stack) := f.part (f.bytes - f.saved) f.saved
def workspace (f : Stack) := f.part f.child (f.caller - f.saved)
def accumulator (f : Stack) := f.part f.child 144
def point (f : Stack) := f.part (f.child + 144) 144
def affine (f : Stack) := f.part (f.child + 144) 96
def result (f : Stack) (slot : Nat) := f.part (f.child + slot) 144
def callee (f : Stack) := f.part 0 f.child

structure Good (f : Stack) : Prop where
  room : f.bytes ≤ f.top.toNat
  fits : 384 + f.saved ≤ f.caller

variable {f : Stack}

theorem Good.valid (h : Good f) : f.area.Valid := stackRegion_valid _ _ h.room

theorem Good.extent (h : Good f) (off n : Nat) (fits : off+n ≤ f.bytes) :
    (f.part off n).Valid := regionSlice_valid _ _ _ h.valid fits

theorem Good.inside (h : Good f) (off n : Nat) (fits : off+n ≤ f.bytes) :
    ∀ p, (f.part off n).Contains p → f.area.Contains p :=
  regionSlice_inside _ _ _ h.valid fits

theorem Good.separate (h : Good f) (a n b m : Nat) (order : a+n ≤ b) (fits : b+m ≤ f.bytes) :
    (f.part a n).Disjoint (f.part b m) := regionSlices_disjoint _ _ _ _ _ h.valid order fits

theorem Good.subset (h : Good f) (a n b m : Nat) (l : b ≤ a) (u : a+n ≤ b+m) (fits : b+m ≤ f.bytes) :
    ∀ p, (f.part a n).Contains p → (f.part b m).Contains p :=
  regionSlice_subset _ _ _ _ _ h.valid l u fits

theorem base (f : Stack) (offset n : Nat) :
    f.part (f.child + offset) n = ⟨f.low + BitVec.ofNat 64 offset,n⟩ := by
  unfold part area stackRegion regionSlice bytes low
  simp only [BitVec.ofNat_add]
  congr 1
  bv_omega

theorem workspace_eq (f : Stack) : f.workspace = ⟨f.low,f.caller - f.saved⟩ := by
  simpa [workspace] using f.base 0 (f.caller - f.saved)

theorem accumulator_eq (f : Stack) : f.accumulator = ⟨f.low,144⟩ := by
  simpa [accumulator] using f.base 0 144

theorem point_eq (f : Stack) : f.point = ⟨f.low + 144#64,144⟩ := f.base 144 144
theorem affine_eq (f : Stack) : f.affine = ⟨f.low + 144#64,96⟩ := f.base 144 96
theorem result_eq (f : Stack) (slot : Nat) :
    f.result slot = ⟨f.low + BitVec.ofNat 64 slot,144⟩ := f.base slot 144

theorem callee_eq (f : Stack) : f.callee = stackRegion f.low f.child := by
  simp only [callee,part,area,bytes,regionSlice,stackRegion,low,BitVec.ofNat_add,BitVec.add_zero,
    BitVec.sub_sub]

theorem Good.saved_eq (h : Good f) : f.savedArea = stackRegion f.top f.saved := by
  have fit := h.fits
  unfold savedArea part area
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (Nat.sub_le ..)]
  rw [show f.bytes - (f.bytes - f.saved) = f.saved by unfold bytes; omega]
  rfl

theorem Good.workspace_fits (h : Good f) : f.child + (f.caller - f.saved) ≤ f.bytes := by
  unfold bytes; omega

theorem Good.workspace_valid (h : Good f) : f.workspace.Valid := h.extent _ _ h.workspace_fits

theorem Good.workspace_saved (h : Good f) : f.workspace.Disjoint f.savedArea :=
  h.separate _ _ _ _ (by have := h.fits; unfold bytes; omega) (by have := h.fits; unfold bytes; omega)

theorem Good.callee_workspace (h : Good f) : f.callee.Disjoint f.workspace :=
  h.separate _ _ _ _ (by omega) h.workspace_fits

theorem Good.point_inside (h : Good f) :
    ∀ p, f.point.Contains p → f.workspace.Contains p :=
  h.subset _ _ _ _ (by omega) (by have := h.fits; omega) h.workspace_fits

theorem Good.result_separate (h : Good f) (slot : Nat) (order : 240 ≤ slot)
    (fit : slot + 144 + f.saved ≤ f.caller) :
    f.accumulator.Disjoint (f.result slot) ∧ f.affine.Disjoint (f.result slot) ∧
    ∀ p, (f.result slot).Contains p → f.workspace.Contains p :=
  ⟨h.separate _ _ _ _ (by omega) (by unfold bytes; omega),
    h.separate _ _ _ _ (by omega) (by unfold bytes; omega),
    h.subset _ _ _ _ (by omega) (by omega) h.workspace_fits⟩

end Stack
end Crypto.BlsAggregateKeys
