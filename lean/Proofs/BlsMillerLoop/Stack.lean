import Proofs.BlsMillerLoop.Grants
import Proofs.HMACSHA256.RegionSlice

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid frame_base_end regionSlice
  regionSlice_inside regionSlice_valid regionSlices_disjoint stackRegion_slice)

/-- Sizes exclude the incoming return slot. Only x86 pushes a fresh return slot on a call. -/
structure Stack where
  sp : Word
  own : Nat
  link : Nat
  depth : Nat

def Stack.size (s : Stack) := s.own + s.link + s.depth
def Stack.full (s : Stack) := stackRegion s.sp s.size
def Stack.localFrame (s : Stack) := stackRegion s.sp s.own
def Stack.body (s : Stack) := s.sp - BitVec.ofNat 64 s.own
def Stack.child (s : Stack) := s.body - BitVec.ofNat 64 s.link
def Stack.returnSlot (s : Stack) : Region := ⟨s.child,s.link⟩
def Stack.fits (s : Stack) := s.size ≤ s.sp.toNat

variable {s : Stack} {len : Nat}

theorem Stack.valid (h : s.fits) : s.full.Valid := stackRegion_valid _ _ h

theorem Stack.body_room (h : s.fits) : s.link + s.depth ≤ s.body.toNat := by
  unfold fits size at h
  have k := frame_base_end s.sp s.own (by omega)
  unfold body
  omega

theorem Stack.available (h : s.fits) : s.depth ≤ s.child.toNat := by
  have room := Stack.body_room h
  have k := frame_base_end s.body s.link (by omega)
  unfold child
  omega

theorem Stack.slice_child (fit : len ≤ s.depth) :
    regionSlice s.full (s.depth-len) len = stackRegion s.child len := by
  rw [full,stackRegion_slice _ _ _ _ (by unfold size;omega)]
  rw [show s.size - (s.depth - len) = s.own+s.link+len by unfold size;omega]
  simp only [stackRegion,child,body,BitVec.ofNat_add,BitVec.sub_sub]

theorem Stack.child_valid (h : s.fits) (fit : len ≤ s.depth) : (stackRegion s.child len).Valid :=
  stackRegion_valid _ _ (fit.trans (Stack.available h))

theorem Stack.child_in (h : s.fits) (fit : len ≤ s.depth) : Within (stackRegion s.child len) s.full := by
  rw [← Stack.slice_child fit]
  exact regionSlice_inside _ _ _ (Stack.valid h) (by change _ ≤ s.size; unfold size;omega)

theorem Stack.slice_local (s : Stack) :
    regionSlice s.full (s.depth+s.link) s.own = s.localFrame := by
  rw [full,stackRegion_slice _ _ _ _ (by unfold size;omega)]
  rw [show s.size - (s.depth+s.link) = s.own by unfold size;omega]
  rfl

theorem Stack.slice_link (s : Stack) :
    regionSlice s.full s.depth s.link = s.returnSlot := by
  rw [full,stackRegion_slice _ _ _ _ (by unfold size;omega)]
  rw [show s.size - s.depth = s.own+s.link by unfold size;omega]
  simp only [returnSlot,child,body,BitVec.ofNat_add,BitVec.sub_sub]

theorem Stack.local_in (h : s.fits) : Within s.localFrame s.full := by
  rw [← s.slice_local]
  exact regionSlice_inside _ _ _ (Stack.valid h) (by change _ ≤ s.size;unfold size;omega)

theorem Stack.link_in (h : s.fits) : Within s.returnSlot s.full := by
  rw [← s.slice_link]
  exact regionSlice_inside _ _ _ (Stack.valid h) (by change _ ≤ s.size;unfold size;omega)

theorem Stack.child_local (h : s.fits) (fit : len ≤ s.depth) :
    (stackRegion s.child len).Disjoint s.localFrame := by
  rw [← Stack.slice_child fit,← s.slice_local]
  apply regionSlices_disjoint <;> first | exact Stack.valid h | omega | (simp only [full,stackRegion,size];omega)

theorem Stack.child_link (h : s.fits) (fit : len ≤ s.depth) :
    (stackRegion s.child len).Disjoint s.returnSlot := by
  rw [← Stack.slice_child fit,← s.slice_link]
  apply regionSlices_disjoint <;> first | exact Stack.valid h | omega | (simp only [full,stackRegion,size];omega)

theorem Stack.link_local (h : s.fits) : s.returnSlot.Disjoint s.localFrame := by
  rw [← s.slice_link,← s.slice_local]
  apply regionSlices_disjoint <;> first | exact Stack.valid h | omega | (simp only [full,stackRegion,size];omega)

#print axioms Stack.valid
#print axioms Stack.body_room
#print axioms Stack.available
#print axioms Stack.slice_child
#print axioms Stack.child_valid
#print axioms Stack.child_in
#print axioms Stack.slice_local
#print axioms Stack.slice_link
#print axioms Stack.local_in
#print axioms Stack.link_in
#print axioms Stack.child_local
#print axioms Stack.child_link
#print axioms Stack.link_local

end Crypto.BlsMillerLoop
