import Proofs.HMACSHA256.RegionSlice
import Proofs.BlsSkToPk.Place

namespace Crypto.BlsSkToPk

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
def workspace (f : Stack) := f.part f.child 320
def scalar (f : Stack) := f.part f.child 32
def source (f : Stack) := f.part (f.child + 32) 144
def result (f : Stack) := f.part (f.child + 176) 144
def callee (f : Stack) := f.part 0 f.child

structure Good (f : Stack) : Prop where
  room : f.bytes ≤ f.top.toNat
  fits : 320 + f.saved ≤ f.caller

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

theorem workspace_eq (f : Stack) : f.workspace = locals f.low := by
  simpa [workspace,locals] using f.base 0 320

theorem scalar_eq (f : Stack) : f.scalar = ⟨f.low,32⟩ := by
  simpa [scalar] using f.base 0 32

theorem source_eq (f : Stack) : f.source = ⟨f.low + 32#64,144⟩ := f.base 32 144
theorem result_eq (f : Stack) : f.result = ⟨f.low + 176#64,144⟩ := f.base 176 144

theorem callee_eq (f : Stack) : f.callee = stackRegion f.low f.child := by
  simp only [callee,part,area,bytes,regionSlice,stackRegion,low,BitVec.ofNat_add,BitVec.add_zero,
    BitVec.sub_sub]

theorem Good.saved_eq (h : Good f) : f.savedArea = stackRegion f.top f.saved := by
  have fit := h.fits
  unfold savedArea part area
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (Nat.sub_le ..)]
  rw [show f.bytes - (f.bytes - f.saved) = f.saved by unfold bytes; omega]
  rfl

theorem Good.placement (h : Good f) {xy one : Address}
    (gx : (⟨xy,96⟩ : Region).Valid) (oz : (⟨one,48⟩ : Region).Valid)
    (g : f.area.Disjoint ⟨xy,96⟩) (o : f.area.Disjoint ⟨one,48⟩) : Placement f.low xy one := by
  have fit : f.child + 320 ≤ f.bytes := by have := h.fits; unfold bytes; omega
  refine ⟨?_,gx,oz,?_,?_⟩ <;> rw [← workspace_eq]
  · exact h.extent _ _ fit
  · exact fun p a => g p ⟨h.inside _ _ fit p a.1,a.2⟩
  · exact fun p a => o p ⟨h.inside _ _ fit p a.1,a.2⟩

end Stack
end Crypto.BlsSkToPk
