import Proofs.BlsHashToG2.Status
import Proofs.BlsHashToG2Point.Room
import Proofs.BlsHashToG2Point.Packet

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 850000

namespace Crypto.BlsHashToG2

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.BlsXmd.ARM64 (Same)

structure Layout where
  msg : ByteArray
  dst : ByteArray
  scratch : Region
  output : Address

namespace Layout

variable (l : Layout)

def out : Region := ⟨l.output,192⟩
def work := regionSlice l.scratch 8 (l.scratch.bytes-8)
def temp := l.work.base + 1416#64
def child : BlsHashToG2Point.Layout := ⟨l.work,l.temp,l.msg,l.dst⟩
def fits := required l.msg l.dst ≤ l.scratch.bytes

structure Valid : Prop where
  scratch : l.scratch.Valid
  header : 8 ≤ l.scratch.bytes
  size : l.scratch.bytes < 2^64
  aligned : l.scratch.base.toNat % 8 = 0
  output : l.out.Valid
  outputAligned : l.output.toNat % 8 = 0
  separate : l.scratch.Disjoint l.out
  domain : BlsXmd.HashDomain l.msg l.dst

variable {l : Layout} (v : l.Valid)
include v

theorem Valid.no_wrap : required l.msg l.dst < 2^64 := by
  have a := v.domain.msg
  have b := v.domain.dst
  unfold required
  omega

theorem Valid.work : l.work.Valid :=
  regionSlice_valid _ _ _ v.scratch (by have := v.header; omega)

theorem Valid.inside (p : Address) : l.work.Contains p → l.scratch.Contains p :=
  regionSlice_inside _ _ _ v.scratch (by have := v.header; omega) p

theorem Valid.work_aligned : l.work.base.toNat % 8 = 0 := by
  change (l.scratch.base + 8#64).toNat % 8 = 0
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,v.aligned]
  decide

theorem Valid.header_away : (⟨l.scratch.base,8⟩ : Region).Disjoint l.work := by
  have h := regionSlices_disjoint _ 0 8 8 (l.scratch.bytes-8) v.scratch (by decide)
    (by have := v.header; omega)
  change (⟨l.scratch.base + 0#64,8⟩ : Region).Disjoint l.work at h
  rw [BitVec.add_zero] at h
  exact h

theorem Valid.capacity (h : l.fits) : 4088 + l.msg.size + l.dst.size ≤ l.work.bytes := by
  change 4096 + l.msg.size + l.dst.size ≤ l.scratch.bytes at h
  change _ ≤ l.scratch.bytes - 8
  have := v.header
  omega

theorem Valid.slot (h : l.fits) : 1416 + 288 ≤ l.work.bytes := by
  have := v.capacity h
  omega

theorem Valid.child (h : l.fits) : l.child.Valid := by
  refine ⟨v.work,regionSlice_valid l.work 1416 288 v.work (v.slot h),Or.inr rfl,
    v.work_aligned,?_,v.capacity h,v.domain⟩
  change (l.work.base + 1416#64).toNat % 8 = 0
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,v.work_aligned]
  decide

theorem Valid.temp_inside (h : l.fits) (p : Address) :
    (pointRegion l.temp).Contains p → l.work.Contains p :=
  regionSlice_inside _ 1416 288 v.work (v.slot h) p

theorem Valid.output_away (h : l.fits) : (pointRegion l.temp).Disjoint l.out :=
  fun p k => v.separate p ⟨v.inside p (v.temp_inside h p k.1),k.2⟩

theorem Valid.room (h : l.fits) {top : Address} {depth : Nat} (a : depth ≤ top.toNat)
    (apart : (stackRegion top depth).Disjoint l.scratch) :
    BlsHashToG2Point.Room l.child top depth := by
  refine ⟨v.child h,a,fun p k => apart p ⟨k.1,v.inside p k.2⟩,?_⟩
  exact fun p k => apart p ⟨k.1,v.inside p (v.temp_inside h p k.2)⟩

end Layout

#print axioms Layout.Valid.no_wrap
#print axioms Layout.Valid.work
#print axioms Layout.Valid.inside
#print axioms Layout.Valid.work_aligned
#print axioms Layout.Valid.header_away
#print axioms Layout.Valid.capacity
#print axioms Layout.Valid.slot
#print axioms Layout.Valid.child
#print axioms Layout.Valid.temp_inside
#print axioms Layout.Valid.output_away
#print axioms Layout.Valid.room

end Crypto.BlsHashToG2
