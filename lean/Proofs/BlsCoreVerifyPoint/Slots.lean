import Proofs.BlsCoreVerifyPoint.Frame
import Proofs.BlsCoreVerifyPoint.Packet
import Proofs.BlsPairingCheck.Write

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsCoreVerifyPoint

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (Within Unchanged aligned_plus flip)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsHashToG2Point (Input Retained Footprint)
open Crypto.HMACSHA256 (stackRegion)

variable {l : Layout} {k : Stack} {r s : Region} {m n u : Arm64.Memory}
  {msg : Input l.hash l.msg} {dst : Input l.hash DST} {depth : Nat}

inductive Slot where
  | header | generator | signature | negative | hash
  deriving DecidableEq

def Slot.offset : Slot → Nat
  | .header => 0
  | .generator => 8
  | .signature => 152
  | .negative => 440
  | .hash => 584

def Slot.width : Slot → Nat
  | .header => 8
  | .generator | .negative => 144
  | .signature | .hash => 288

def Layout.slot (l : Layout) (a : Slot) := regionSlice l.work a.offset a.width

theorem Layout.header (l : Layout) : l.slot .header = (⟨l.work.base,8⟩ : Region) := by
  simp only [slot,regionSlice,Slot.offset,Slot.width,BitVec.add_zero]

theorem Slot.end_le (a : Slot) : a.offset + a.width ≤ 880 := by cases a <;> decide

theorem Slot.order {a b : Slot} (h : a ≠ b) :
    a.offset + a.width ≤ b.offset ∨ b.offset + b.width ≤ a.offset := by
  cases a <;> cases b <;> first | contradiction | decide

variable {a b : Slot}

theorem Layout.Valid.slot (v : l.Valid) (a : Slot) : (l.slot a).Valid :=
  regionSlice_valid _ _ _ v.work (a.end_le.trans (by have := v.room; omega))

theorem Layout.Valid.inside (v : l.Valid) (a : Slot) : Within (l.slot a) l.work :=
  regionSlice_inside _ _ _ v.work (a.end_le.trans (by have := v.room; omega))

theorem Layout.Valid.distinct (v : l.Valid) (h : a ≠ b) : (l.slot a).Disjoint (l.slot b) := by
  rcases Slot.order h with f|f
  · exact regionSlices_disjoint _ _ _ _ _ v.work f (b.end_le.trans (by have := v.room; omega))
  · exact flip (regionSlices_disjoint _ _ _ _ _ v.work f (a.end_le.trans (by have := v.room; omega)))

theorem Layout.Valid.area_sep (v : l.Valid) (a : Slot) : (l.slot a).Disjoint l.area :=
  regionSlices_disjoint _ _ _ 880 (l.work.bytes-880) v.work a.end_le (by have := v.room; omega)

theorem Layout.Valid.header_valid (v : l.Valid) : (⟨l.work.base,8⟩ : Region).Valid := by
  rw [← l.header]
  exact v.slot _

theorem Space.saved (h : Space l k) (a : Slot) : k.full.Disjoint (l.slot a) :=
  fun p x => h.work p ⟨x.1,h.layout.inside a p x.2⟩

theorem Space.hash_keeps {phase : BlsHashToG2Point.Phase} (h : Space l k) (d : depth ≤ k.depth)
    (f : Footprint l.hash k.child depth m n phase) (ne : a ≠ .hash) : Unchanged m n (l.slot a) :=
  fun p x => f.frame p (fun i => h.layout.area_sep a p ⟨x,i⟩)
    (fun i => h.saved a p ⟨Stack.child_in h.room d p i,x⟩)
    (fun _ i => h.layout.distinct ne p ⟨x,i⟩)

theorem Space.hash_out {phase : BlsHashToG2Point.Phase} (h : Space l k) (d : depth ≤ k.depth)
    (f : Footprint l.hash k.child depth m n phase) : n.read64 l.valid = m.read64 l.valid :=
  BlsPairingCheck.keep_word (fun p x => f.frame p
    (fun i => h.layout.separate p ⟨h.layout.area_in p i,x⟩)
    (fun i => h.out p ⟨Stack.child_in h.room d p i,x⟩)
    (fun _ i => h.layout.separate p ⟨h.layout.inside .hash p i,x⟩)) h.layout.out

#print axioms Layout.header
#print axioms Slot.end_le
#print axioms Slot.order
#print axioms Layout.Valid.slot
#print axioms Layout.Valid.inside
#print axioms Layout.Valid.distinct
#print axioms Layout.Valid.area_sep
#print axioms Layout.Valid.header_valid
#print axioms Space.saved
#print axioms Space.hash_keeps
#print axioms Space.hash_out

end Crypto.BlsCoreVerifyPoint
