import Proofs.BlsCoreVerifyPoint.Trail
import Proofs.BlsPairingCheck.Access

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


structure Child (k : Stack) (depth : Nat) (r : Region) (m n : Arm64.Memory) : Prop where
  bound : depth ≤ k.depth
  access : Retained m n
  frame : ∀ p, ¬(stackRegion k.child depth).Contains p → ¬r.Contains p → n.cells p = m.cells p

theorem Child.keeps (h : Child k depth r m n) (fit : k.fits)
    (ext : k.full.Disjoint s) (away : r.Disjoint s) : Unchanged m n s :=
  fun p hit => h.frame p (fun x => ext p ⟨Stack.child_in fit h.bound p x,hit⟩)
    (fun x => away p ⟨x,hit⟩)

theorem Child.trail (h : Child k depth r m n) (v : Space l k) (room : 16 ≤ k.own)
    (inside : ∀ p, r.Contains p → l.work.Contains p ∨ (flag k).Contains p) :
    Trail l k m n := by
  refine ⟨⟨h.access,?_⟩,?_⟩
  · intro p w _ st
    apply h.frame p (fun x => st (Stack.child_in v.room h.bound p x))
    exact fun x => (inside p x).elim w (fun f =>
      st (Stack.local_in v.room p (flag_local v.room room p f)))
  · intro p hit
    have localHit := saved_local v.room room p hit
    apply h.frame p (fun x => Stack.child_local v.room h.bound p ⟨x,localHit⟩)
    exact fun x => (inside p x).elim (fun w => v.work p ⟨Stack.local_in v.room p localHit,w⟩)
      (fun f => flag_saved v.room room p ⟨f,hit⟩)

theorem Child.slot (h : Child k depth r m n) (v : Space l k) (room : 16 ≤ k.own)
    (w : Within r l.work) : Trail l k m n ∧ Unchanged m n l.out :=
  ⟨h.trail v room (fun p hit => Or.inl (w p hit)),
   h.keeps v.room v.out (fun p hit => v.layout.separate p ⟨w p hit.1,hit.2⟩)⟩

theorem Child.local_flag (h : Child k depth (flag k) m n) (v : Space l k) (room : 16 ≤ k.own) :
    Trail l k m n ∧ Unchanged m n l.out ∧ Unchanged m n (l.slot .signature) := by
  have kept (s : Region) (a : k.full.Disjoint s) : Unchanged m n s :=
    h.keeps v.room a (fun p hit => a p ⟨Stack.local_in v.room p (flag_local v.room room p hit.1),hit.2⟩)
  exact ⟨h.trail v room (fun _ hit => Or.inr hit),kept _ v.out,kept _ (v.saved .signature)⟩

theorem Trail.hash {phase : BlsHashToG2Point.Phase} (h : Space l k) (room : 16 ≤ k.own)
    (d : depth ≤ k.depth) (f : Footprint l.hash k.child depth m n phase) : Trail l k m n := by
  refine ⟨Effect.hash h d f,?_⟩
  intro p hit
  have loc := saved_local h.room room p hit
  have far : ¬l.work.Contains p := fun x => h.work p ⟨Stack.local_in h.room p loc,x⟩
  exact f.frame p (fun x => far (h.layout.area_in p x))
    (fun x => Stack.child_local h.room d p ⟨x,loc⟩) (fun _ x => far (h.layout.inside .hash p x))

theorem Trail.pair (h : Space l k) (room : 16 ≤ k.own) (d : depth ≤ k.depth)
    (access : Retained m n) (f : BlsPairingCheck.Preserves l.check (stackRegion k.child depth) m n) :
    Trail l k m n := by
  refine ⟨⟨access,?_⟩,?_⟩
  · intro p w o st
    apply f
    rintro (x|x|x)
    · exact o x
    · exact w (h.layout.scratch_in p x)
    · exact st (Stack.child_in h.room d p x)
  · intro p hit
    have loc := saved_local h.room room p hit
    have full := Stack.local_in h.room p loc
    apply f
    rintro (x|x|x)
    · exact h.out p ⟨full,x⟩
    · exact h.work p ⟨full,h.layout.scratch_in p x⟩
    · exact Stack.child_local h.room d p ⟨x,loc⟩

theorem Trail.call_link (h : Space l k) (room : 16 ≤ k.own) (access : Retained m n)
    (f : ∀ p, ¬k.returnSlot.Contains p → n.cells p = m.cells p) :
    Trail l k m n ∧ Unchanged m n l.work ∧ Unchanged m n l.out := by
  refine ⟨⟨⟨access,fun p _ _ st => f p (fun x => st (Stack.link_in h.room p x))⟩,?_⟩,?_,?_⟩
  · exact fun p hit => f p (fun x => Stack.link_local h.room p ⟨x,saved_local h.room room p hit⟩)
  · exact fun p hit => f p (fun x => h.work p ⟨Stack.link_in h.room p x,hit⟩)
  · exact fun p hit => f p (fun x => h.out p ⟨Stack.link_in h.room p x,hit⟩)

#print axioms Child.keeps
#print axioms Child.trail
#print axioms Child.slot
#print axioms Child.local_flag
#print axioms Trail.hash
#print axioms Trail.pair
#print axioms Trail.call_link

end Crypto.BlsCoreVerifyPoint
