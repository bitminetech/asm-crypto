import Proofs.BlsCoreVerifyPoint.Result
import Proofs.BlsHashToG2Point.Whole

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
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside copiedRegion copyWords copied_outside words_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsPairingCheck (read_stored outside_store keep_word)
open Crypto.BlsSkToPk (install Literals)
open EthLib.Cryptography.Bls (G1 G2)
variable {p xy one : Word}
open Crypto.BlsG1Affine (decode)
open Crypto.BlsG1Double (readPoint)
variable {a : BlsG1Neg.Point} {sig : BlsG2Uncompress.Input} {code : Word}


open Crypto.HMACSHA256.ARM64 (writeWords)

def saved (k : Stack) := regionSlice k.localFrame 16 (k.own-16)
def flag (k : Stack) : Region := ⟨k.body,8⟩

theorem local_valid (h : k.fits) : k.localFrame.Valid :=
  HMACSHA256.stackRegion_valid _ _ (by have t : k.size ≤ k.sp.toNat := h;unfold Stack.size at t;omega)

theorem saved_local (h : k.fits) (room : 16 ≤ k.own) : Within (saved k) k.localFrame :=
  regionSlice_inside _ _ _ (local_valid h) (by change _ ≤ k.own;omega)

theorem flag_slice (k : Stack) : regionSlice k.localFrame 0 8 = flag k := by
  simp [regionSlice,flag,Stack.localFrame,Stack.body,stackRegion]

theorem flag_valid (h : k.fits) (room : 16 ≤ k.own) : (flag k).Valid := by
  rw [← flag_slice]
  exact regionSlice_valid _ _ _ (local_valid h) (by change _ ≤ k.own;omega)

theorem flag_local (h : k.fits) (room : 16 ≤ k.own) : Within (flag k) k.localFrame := by
  rw [← flag_slice]
  exact regionSlice_inside _ _ _ (local_valid h) (by change _ ≤ k.own;omega)

theorem flag_saved (h : k.fits) (room : 16 ≤ k.own) : (flag k).Disjoint (saved k) := by
  rw [← flag_slice]
  exact regionSlices_disjoint _ _ _ _ _ (local_valid h) (by decide) (by change _ ≤ k.own;omega)

structure Trail (l : Layout) (k : Stack) (m n : Arm64.Memory) : Prop extends Effect l k m n where
  save : Unchanged m n (saved k)

theorem Trail.refl (l : Layout) (k : Stack) (m : Arm64.Memory) : Trail l k m m :=
  ⟨.refl _ _ _,fun _ _ => rfl⟩

theorem Trail.trans (x : Trail l k m n) (y : Trail l k n u) : Trail l k m u :=
  ⟨x.toEffect.trans y.toEffect,fun p hit => (y.save p hit).trans (x.save p hit)⟩

theorem Trail.local_write (h : Space l k) (room : 16 ≤ k.own) (a : Retained m n)
    (frame : ∀ p, ¬l.work.Contains p → ¬l.out.Contains p → n.cells p = m.cells p) :
    Trail l k m n := by
  refine ⟨⟨a,fun p w o _ => frame p w o⟩,?_⟩
  intro p hit
  have stack := Stack.local_in h.room p (saved_local h.room room p hit)
  exact frame p (fun x => h.work p ⟨stack,x⟩) (fun x => h.out p ⟨stack,x⟩)

theorem Trail.clear (h : Space l k) (room : 16 ≤ k.own) (m : Arm64.Memory) :
    Trail l k m (m.write64 l.valid 0) :=
  Trail.local_write h room (.store _ _ _) (fun p _ o => outside_store _ _ h.layout.out p o)

theorem copy_access (m : Arm64.Memory) (d s : Word) (i : Nat) : Retained m (copyWords m d s i) := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact ih.trans (.store _ _ _)

/-- The first 144 bytes of the future hash output hold the public key only until negation. -/
def stagedKey (l : Layout) := copiedRegion l.q 18

theorem Layout.Valid.staged (v : l.Valid) : (stagedKey l).Valid :=
  regionSlice_valid l.work 584 144 v.work (by have := v.room;omega)

theorem Layout.Valid.in_hash (v : l.Valid) : Within (stagedKey l) (l.slot .hash) := by
  have e : stagedKey l = regionSlice (l.slot .hash) 0 144 := by
    simp only [stagedKey,copiedRegion,Layout.q,Layout.slot,regionSlice,Slot.offset,BitVec.add_zero]
  rw [e]
  exact regionSlice_inside _ _ _ (v.slot .hash) (by change 0+144 ≤ 288;decide)

theorem Layout.Valid.staged_in (v : l.Valid) : Within (stagedKey l) l.work :=
  fun p hit => v.inside .hash p (v.in_hash p hit)

theorem Layout.Valid.staged_apart (v : l.Valid) : (stagedKey l).Disjoint (l.slot .negative) :=
  fun p hit => v.distinct (by decide : Slot.hash ≠ Slot.negative) p ⟨v.in_hash p hit.1,hit.2⟩

def copiedKey (l : Layout) (m : Arm64.Memory) := copyWords m l.q l.point 18

theorem Trail.key (h : Space l k) (room : 16 ≤ k.own) (m : Arm64.Memory) :
    Trail l k m (copiedKey l m) :=
  Trail.local_write h room (copy_access m l.q l.point 18)
    (fun p w _ => copied_outside m l.q l.point 18 h.layout.staged p
      (fun hit => w (h.layout.staged_in p hit)))

theorem Trail.install (h : Space l k) (room : 16 ≤ k.own) (m : Arm64.Memory) (xy one : Word) :
    Trail l k m (publish l m xy one) := by
  refine Trail.local_write h room (((copy_access m l.g xy 12).trans
    (copy_access _ (l.g+96#64) one 6)).trans (.store _ _ _)) ?_
  intro p w _
  have notHead : ¬(l.slot .header).Contains p := fun hit => w (h.layout.inside .header p hit)
  rw [l.header] at notHead
  exact (outside_store _ _ h.layout.header_valid p notHead).trans
    (setup_outside m xy one (p := l.g) (h.layout.slot .generator) p
      (fun hit => w (h.layout.inside .generator p hit)))

theorem Checked.copy (h : Checked l sig m) (v : l.Valid) : Checked l sig (copiedKey l m) := by
  apply h.keep v
  · exact fun p hit => copied_outside m l.q l.point 18 v.staged p
      (fun hn => v.distinct (by decide : Slot.hash ≠ Slot.signature) p ⟨v.in_hash p hn,hit⟩)
  · exact fun p hit => copied_outside m l.q l.point 18 v.staged p
      (fun hn => v.separate p ⟨v.staged_in p hn,hit⟩)

#print axioms local_valid
#print axioms saved_local
#print axioms flag_slice
#print axioms flag_valid
#print axioms flag_local
#print axioms flag_saved
#print axioms Trail.refl
#print axioms Trail.trans
#print axioms Trail.local_write
#print axioms Trail.clear
#print axioms copy_access
#print axioms Layout.Valid.staged
#print axioms Layout.Valid.in_hash
#print axioms Layout.Valid.staged_in
#print axioms Layout.Valid.staged_apart
#print axioms Trail.key
#print axioms Trail.install
#print axioms Checked.copy

end Crypto.BlsCoreVerifyPoint
