import Proofs.KzgVerifyImpl.Layout
import Proofs.BlsMillerLoop.PassFrame

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (Within Unchanged aligned_plus flip Stack)

inductive Slot where
  | commitment | proof | z | y | scalar | count | p | h | copy | q | work
  deriving DecidableEq

def Slot.offset : Slot → Nat
  | .commitment => 0
  | .proof => 144
  | .z => 288
  | .y => 320
  | .scalar => 352
  | .count => 384
  | .p => 392
  | .h => 536
  | .copy => 824
  | .q => 968
  | .work => 1256

def Slot.width : Slot → Nat
  | .commitment => 144
  | .proof => 144
  | .z => 32
  | .y => 32
  | .scalar => 32
  | .count => 8
  | .p => 144
  | .h => 288
  | .copy => 144
  | .q => 288
  | .work => 4608

def Layout.slot (l : Layout) (a : Slot) := regionSlice l.state a.offset a.width

def Layout.ptr (l : Layout) : Slot → Word
  | .commitment => l.area
  | .proof => l.proof
  | .z => l.z
  | .y => l.y
  | .scalar => l.scalar
  | .count => l.pairs
  | .p => l.p
  | .h => l.h
  | .copy => l.copy
  | .q => l.q
  | .work => l.work

theorem Layout.at_slot (l : Layout) (a : Slot) : l.slot a = (⟨l.ptr a,a.width⟩ : Region) := by
  cases a <;> simp only [slot,ptr,state,regionSlice,Slot.offset,BitVec.add_zero,Layout.p,Layout.h,
    Layout.copy,Layout.q,Layout.pairs,BitVec.add_assoc] <;> rfl

theorem Slot.end_le (a : Slot) : a.offset + a.width ≤ 5864 := by cases a <;> decide

theorem Slot.order {a b : Slot} (h : a ≠ b) :
    a.offset + a.width ≤ b.offset ∨ b.offset + b.width ≤ a.offset := by
  cases a <;> cases b <;> first | contradiction | decide

structure Space (l : Layout) (k : Stack) : Prop where
  layout : l.Valid
  room : k.fits
  key : k.full.Disjoint l.key
  state : k.full.Disjoint l.state
  out : k.full.Disjoint l.out

variable {l : Layout} {k : Stack} {a b : Slot}

theorem Layout.Valid.slot (v : l.Valid) (a : Slot) : (l.slot a).Valid :=
  regionSlice_valid _ _ _ v.state a.end_le

theorem Layout.Valid.inside (v : l.Valid) (a : Slot) : Within (l.slot a) l.state :=
  regionSlice_inside _ _ _ v.state a.end_le

theorem Layout.Valid.distinct (v : l.Valid) (h : a ≠ b) : (l.slot a).Disjoint (l.slot b) := by
  rcases Slot.order h with f|f
  · exact regionSlices_disjoint _ _ _ _ _ v.state f b.end_le
  · exact flip (regionSlices_disjoint _ _ _ _ _ v.state f a.end_le)

theorem Layout.Valid.extent (v : l.Valid) (a : Slot) : (⟨l.ptr a,a.width⟩ : Region).Valid :=
  (l.at_slot a) ▸ v.slot a

theorem Layout.Valid.aligned (v : l.Valid) (a : Slot) : (l.ptr a).toNat % 8 = 0 := by
  have e := congrArg Region.base (l.at_slot a)
  change l.area + BitVec.ofNat 64 a.offset = l.ptr a at e
  rw [← e]
  exact aligned_plus v.areaAligned (by cases a <;> decide)

theorem Space.saved (h : Space l k) (a : Slot) : k.full.Disjoint (l.slot a) :=
  fun p x => h.state p ⟨x.1,h.layout.inside a p x.2⟩

#print axioms Layout.at_slot
#print axioms Slot.end_le
#print axioms Slot.order
#print axioms Layout.Valid.slot
#print axioms Layout.Valid.inside
#print axioms Layout.Valid.distinct
#print axioms Layout.Valid.extent
#print axioms Layout.Valid.aligned
#print axioms Space.saved

end Crypto.Kzg.VerifyImpl
