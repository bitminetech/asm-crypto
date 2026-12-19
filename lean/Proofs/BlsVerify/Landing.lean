import Proofs.BlsVerify.Answer

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1600000
namespace Crypto.BlsVerify

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsCoreVerify (wire publicKey Effect)
open Crypto.BlsXmd.ARM64 (Same)
open EthLib.Cryptography.Bls.Signatures (DST)

variable {l : Layout} {msg : Input l.child.hash l.msg} {dst : Input l.child.hash DST}
  {k j : Stack} {m n o : Arm64.Memory} {sc : BorrowScope} {code : Address}

structure Landing (k j : Stack) (m n : Arm64.Memory) : Prop where
  nested : Nested k j
  access : Retained m n
  pushed : ∀ p, ¬k.returnSlot.Contains p → n.cells p = m.cells p

theorem Landing.frame (u : Landing k j n o) (f : Frame k m n) (fit : k.fits) : Frame k m o :=
  ⟨f.access.trans u.access,fun p z => (u.pushed p (fun h => z (Stack.link_in fit p h))).trans
    (f.outside p z)⟩

theorem Landing.locals (u : Landing k j m n) (fit : k.fits) : Unchanged m n k.localFrame :=
  fun p h => u.pushed p (fun x => Stack.link_local fit p ⟨x,h⟩)

theorem Landing.saved (u : Landing k j m n) (v : Space l k msg dst)
    (e : Effect l.child j n o) : Unchanged m o k.localFrame :=
  fun p x => (u.nested.restore v e p x).trans (u.locals v.room p x)

theorem Space.whole (v : Space l k msg dst) (fit : l.fits) : BlsCoreVerify.Space l.child k :=
  ⟨v.valid.child fit,v.room,v.key,v.signature,
   fun p z => v.work p ⟨z.1,v.valid.inside p z.2⟩,v.out⟩

theorem Stack_link_valid (fit : k.fits) : k.returnSlot.Valid := by
  rw [← Stack.slice_link]
  apply HMACSHA256.regionSlice_valid _ _ _ (Stack.valid fit)
  change k.depth + k.link ≤ k.size
  unfold Stack.size
  omega

theorem Nested.link (z : Nested k j) (fit : k.fits) : j.full.Disjoint k.returnSlot := by
  unfold Stack.full
  rw [z.sp]
  exact Stack.child_link fit z.depth

#print axioms Landing.frame
#print axioms Landing.locals
#print axioms Landing.saved
#print axioms Space.whole
#print axioms Stack_link_valid
#print axioms Nested.link

end Crypto.BlsVerify
