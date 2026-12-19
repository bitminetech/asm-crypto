import Proofs.BlsSign.Agreement
import Proofs.BlsHashToG2Point.Room
import Proofs.BlsHashToG2Point.Packet

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 850000

namespace Crypto.BlsSign
open EthLib.Cryptography.Bls.Signatures (DST)

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.BlsXmd.ARM64 (Same)

structure Layout where
  msg : ByteArray
  key : Address
  scratch : Region
  output : Address

namespace Layout

variable (l : Layout)

def out : Region := ⟨l.output,96⟩
def secret : Region := ⟨l.key,32⟩
def work := regionSlice l.scratch 8 (l.scratch.bytes-8)
def temp := l.work.base
def product := l.temp + 288#64
def workspace := regionSlice l.work 288 (l.work.bytes - 288)
def child : BlsHashToG2Point.Layout := ⟨l.workspace,l.temp,l.msg,DST⟩
def fits := required l.msg ≤ l.scratch.bytes

structure Valid : Prop where
  scratch : l.scratch.Valid
  header : 8 ≤ l.scratch.bytes
  size : l.scratch.bytes < 2^64
  aligned : l.scratch.base.toNat % 8 = 0
  output : l.out.Valid
  outputAligned : l.output.toNat % 8 = 0
  separate : l.scratch.Disjoint l.out
  key : l.secret.Valid
  keyAligned : l.key.toNat % 8 = 0
  keyScratch : l.secret.Disjoint l.scratch
  keyOut : l.secret.Disjoint l.out
  domain : BlsXmd.HashDomain l.msg DST

variable {l : Layout} (v : l.Valid)
include v

theorem Valid.no_wrap : required l.msg < 2^64 := by
  have a := v.domain.msg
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

theorem Valid.capacity (h : l.fits) : 8184 + l.msg.size ≤ l.work.bytes := by
  change 8192 + l.msg.size ≤ l.scratch.bytes at h
  change _ ≤ l.scratch.bytes - 8
  have := v.header
  omega

theorem Valid.first_slot (h : l.fits) : 288 ≤ l.work.bytes := by
  have := v.capacity h
  omega

theorem Valid.workspace (h : l.fits) : l.workspace.Valid :=
  regionSlice_valid _ _ _ v.work (by have := v.first_slot h; omega)

theorem Valid.workspace_inside (h : l.fits) (p : Address) :
    l.workspace.Contains p → l.work.Contains p :=
  regionSlice_inside _ _ _ v.work (by have := v.first_slot h; omega) p

theorem Valid.product_aligned : l.product.toNat % 8 = 0 := by
  change (l.work.base + 288#64).toNat % 8 = 0
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,v.work_aligned]
  decide

theorem Valid.slot_disjoint (h : l.fits) : (pointRegion l.temp).Disjoint l.workspace := by
  have d := regionSlices_disjoint _ 0 288 288 (l.work.bytes-288) v.work (by decide)
    (by have := v.first_slot h; omega)
  change (pointRegion (l.work.base + 0#64)).Disjoint l.workspace at d
  rw [BitVec.add_zero] at d
  exact d

theorem Valid.temp (h : l.fits) : (pointRegion l.temp).Valid := by
  have t := regionSlice_valid _ 0 288 v.work (v.first_slot h)
  change (pointRegion (l.work.base + 0#64)).Valid at t
  rw [BitVec.add_zero] at t
  exact t

theorem Valid.child (h : l.fits) : l.child.Valid := by
  refine ⟨v.workspace h,v.temp h,Or.inl (fun p i => v.slot_disjoint h p ⟨i.2,i.1⟩),
    v.product_aligned,v.work_aligned,?_,v.domain⟩
  change 4088 + l.msg.size + DST.size ≤ l.work.bytes - 288
  have len : DST.size = 43 := by decide +kernel
  have := v.capacity h
  omega

theorem Valid.temp_inside (h : l.fits) (p : Address) :
    (pointRegion l.temp).Contains p → l.work.Contains p := by
  have i := regionSlice_inside _ 0 288 v.work (v.first_slot h) p
  change (pointRegion (l.work.base + 0#64)).Contains p → _ at i
  rw [BitVec.add_zero] at i
  exact i

theorem Valid.product (h : l.fits) : (pointRegion l.product).Valid :=
  regionSlice_valid l.work 288 288 v.work (by have := v.capacity h; omega)

theorem Valid.product_inside (h : l.fits) (p : Address) :
    (pointRegion l.product).Contains p → l.work.Contains p :=
  regionSlice_inside l.work 288 288 v.work (by have := v.capacity h; omega) p

theorem Valid.slots (h : l.fits) : (pointRegion l.temp).Disjoint (pointRegion l.product) := by
  have d := regionSlices_disjoint _ 0 288 288 288 v.work (by decide) (by have := v.capacity h; omega)
  change (pointRegion (l.work.base + 0#64)).Disjoint (pointRegion l.product) at d
  rw [BitVec.add_zero] at d
  exact d

theorem Valid.output_away (h : l.fits) : (pointRegion l.product).Disjoint l.out :=
  fun p k => v.separate p ⟨v.inside p (v.product_inside h p k.1),k.2⟩

theorem Valid.room (h : l.fits) {top : Address} {depth : Nat} (a : depth ≤ top.toNat)
    (apart : (stackRegion top depth).Disjoint l.scratch) :
    BlsHashToG2Point.Room l.child top depth := by
  refine ⟨v.child h,a,fun p k => apart p ⟨k.1,v.inside p (v.workspace_inside h p k.2)⟩,?_⟩
  exact fun p k => apart p ⟨k.1,v.inside p (v.temp_inside h p k.2)⟩

end Layout

#print axioms Layout.Valid.no_wrap
#print axioms Layout.Valid.work
#print axioms Layout.Valid.inside
#print axioms Layout.Valid.work_aligned
#print axioms Layout.Valid.header_away
#print axioms Layout.Valid.capacity
#print axioms Layout.Valid.first_slot
#print axioms Layout.Valid.workspace
#print axioms Layout.Valid.workspace_inside
#print axioms Layout.Valid.product_aligned
#print axioms Layout.Valid.slot_disjoint
#print axioms Layout.Valid.temp
#print axioms Layout.Valid.child
#print axioms Layout.Valid.temp_inside
#print axioms Layout.Valid.product
#print axioms Layout.Valid.product_inside
#print axioms Layout.Valid.slots
#print axioms Layout.Valid.output_away
#print axioms Layout.Valid.room

end Crypto.BlsSign
