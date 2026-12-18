import Proofs.HMACSHA256.RegionSlice

namespace Crypto.BlsAggregate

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
def accumulator (f : Stack) := f.part f.child 288
def point (f : Stack) := f.part (f.child + 288) 288
def result (f : Stack) (slot : Nat) := f.part (f.child + slot) 288
def callee (f : Stack) := f.part 0 f.child

structure Good (f : Stack) : Prop where
  room : f.bytes ≤ f.top.toNat
  fits : 864 + f.saved ≤ f.caller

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

theorem accumulator_eq (f : Stack) : f.accumulator = ⟨f.low,288⟩ := by
  simpa [accumulator] using f.base 0 288

theorem point_eq (f : Stack) : f.point = ⟨f.low + 288#64,288⟩ := f.base 288 288
theorem result_eq (f : Stack) (slot : Nat) :
    f.result slot = ⟨f.low + BitVec.ofNat 64 slot,288⟩ := f.base slot 288

theorem callee_eq (f : Stack) : f.callee = stackRegion f.low f.child := by
  simp only [callee,part,area,bytes,regionSlice,stackRegion,low,BitVec.ofNat_add,BitVec.add_zero,
    BitVec.sub_sub]

theorem Good.saved_eq (h : Good f) : f.savedArea = stackRegion f.top f.saved := by
  have fit := h.fits
  unfold savedArea part area
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (Nat.sub_le ..)]
  rw [show f.bytes - (f.bytes - f.saved) = f.saved by unfold bytes; omega]
  rfl

theorem Good.workspace_fits (_h : Good f) : f.child + (f.caller - f.saved) ≤ f.bytes := by
  unfold bytes; omega

theorem Good.workspace_valid (h : Good f) : f.workspace.Valid := h.extent _ _ h.workspace_fits

theorem Good.workspace_saved (h : Good f) : f.workspace.Disjoint f.savedArea :=
  h.separate _ _ _ _ (by have := h.fits; unfold bytes; omega) (by have := h.fits; unfold bytes; omega)

theorem Good.callee_workspace (h : Good f) : f.callee.Disjoint f.workspace :=
  h.separate _ _ _ _ (by omega) h.workspace_fits

theorem Good.point_inside (h : Good f) :
    ∀ p, f.point.Contains p → f.workspace.Contains p :=
  h.subset _ _ _ _ (by omega) (by have := h.fits; omega) h.workspace_fits

/-- The two accumulators swap after each accepted signature. -/
def address (f : Stack) (right : Bool) : Address := if right then f.low + 576#64 else f.low

def buffer (f : Stack) (right : Bool) := f.result (if right then 576 else 0)

theorem buffer_eq (f : Stack) (right : Bool) : f.buffer right = ⟨f.address right,288⟩ := by
  cases right <;> simp [buffer,result_eq,address]

theorem Good.buffer_valid (g : f.Good) (right : Bool) : (f.buffer right).Valid := by
  have := g.fits
  cases right <;> apply g.extent <;> simp [bytes] <;> omega

theorem Good.buffer_inside (g : f.Good) (right : Bool) (p : Address)
    (hit : (f.buffer right).Contains p) : f.workspace.Contains p := by
  have := g.fits
  cases right <;> apply g.subset _ _ _ _ _ _ g.workspace_fits p hit <;> simp <;> omega

theorem Good.point_buffer (g : f.Good) (right : Bool) : f.point.Disjoint (f.buffer right) := by
  have := g.fits
  cases right
  · have h : (f.buffer false).Disjoint f.point :=
      g.separate _ _ _ _ (by simp) (by unfold bytes;omega)
    exact fun p hit => h p ⟨hit.2,hit.1⟩
  · exact g.separate _ _ _ _ (by simp) (by simp [bytes];omega)

theorem Good.opposite (g : f.Good) (right : Bool) :
    (f.buffer right).Disjoint (f.buffer (!right)) := by
  have := g.fits
  have h : (f.buffer false).Disjoint (f.buffer true) :=
    g.separate _ _ _ _ (by simp) (by simp [bytes];omega)
  cases right
  · exact h
  · exact fun p hit => h p ⟨hit.2,hit.1⟩

end Stack

#print axioms Stack.Good.valid
#print axioms Stack.Good.extent
#print axioms Stack.Good.inside
#print axioms Stack.Good.separate
#print axioms Stack.Good.subset
#print axioms Stack.base
#print axioms Stack.workspace_eq
#print axioms Stack.accumulator_eq
#print axioms Stack.point_eq
#print axioms Stack.result_eq
#print axioms Stack.callee_eq
#print axioms Stack.Good.saved_eq
#print axioms Stack.Good.workspace_fits
#print axioms Stack.Good.workspace_valid
#print axioms Stack.Good.workspace_saved
#print axioms Stack.Good.callee_workspace
#print axioms Stack.Good.point_inside
#print axioms Stack.buffer_eq
#print axioms Stack.Good.buffer_valid
#print axioms Stack.Good.buffer_inside
#print axioms Stack.Good.point_buffer
#print axioms Stack.Good.opposite

end Crypto.BlsAggregate
