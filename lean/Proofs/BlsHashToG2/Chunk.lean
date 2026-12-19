import Proofs.BlsHashToG2.Advance

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 850000

namespace Crypto.BlsHashToG2

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.BlsXmd.ARM64 (Same)

open Crypto.BlsHashToG2Point (savedAt)
variable {l : Layout} {top p : Address} {depth own saved gap child : Nat}

theorem chunk_aligned (aligned : p.toNat % 8 = 0) (i : Fin 4) :
    (chunk p i).base.toNat % 8 = 0 := by
  simp only [chunk,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  rw [Nat.add_mod,aligned,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  omega

namespace Area

variable (g : Area l top depth saved own gap child)
include g

theorem wide : Area l top depth saved own 0 (gap+child) := by
  have := g.bound
  exact ⟨g.room,g.fits,g.front,by omega⟩

theorem chunk_stack (i : Fin 4) :
    (stackRegion (savedAt top own) (gap+child)).Disjoint (chunk (savedAt top own) i) :=
  fun p h => g.wide.output_stack p ⟨chunk_inside g.valid i p h.2,h.1⟩

theorem separate (i : Fin 4) :
    (stackRegion (savedAt top own) (gap+child)).Disjoint (chunk l.output i) :=
  fun p h => g.room.output p ⟨g.wide.below h.1,chunk_inside g.room.valid.output i p h.2⟩

theorem disjoint (i : Fin 4) :
    (chunk l.output i).Disjoint (chunk (savedAt top own) i) := by
  have := g.bound
  exact fun p h => g.room.output p
    ⟨g.room.sub (by omega) (g.inside (chunk_inside g.valid i p h.2)),
      chunk_inside g.room.valid.output i p h.1⟩

theorem stack_width : (stackRegion (savedAt top own) (gap+child)).Valid :=
  stackRegion_valid _ _ g.wide.available

end Area

#print axioms chunk_aligned
#print axioms Area.wide
#print axioms Area.chunk_stack
#print axioms Area.separate
#print axioms Area.disjoint
#print axioms Area.stack_width

end Crypto.BlsHashToG2
