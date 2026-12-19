import Proofs.BlsCoreVerifyPoint.Layout
import Proofs.BlsHashToG2Point.Footprint
import Proofs.BlsHashToG2Point.Initialize
import Proofs.BlsMillerLoop.PassFrame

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

structure Space (l : Layout) (k : Stack) : Prop where
  layout : l.Valid
  room : k.fits
  key : k.full.Disjoint l.key
  signature : k.full.Disjoint l.sig
  work : k.full.Disjoint l.work
  out : k.full.Disjoint l.out

structure Stable (l : Layout) (k : Stack) (r : Region) : Prop where
  valid : r.Valid
  stack : k.full.Disjoint r
  work : l.work.Disjoint r
  out : l.out.Disjoint r

structure Effect (l : Layout) (k : Stack) (m n : Arm64.Memory) : Prop where
  access : Retained m n
  frame : ∀ p, ¬l.work.Contains p → ¬l.out.Contains p → ¬k.full.Contains p →
    n.cells p = m.cells p

structure Arguments (l : Layout) (k : Stack) (msg : Input l.hash l.msg) (dst : Input l.hash DST) : Prop where
  space : Space l k
  message : Stable l k msg.region
  tag : Stable l k dst.region

structure Contents (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (m : Arm64.Memory) : Prop where
  message : msg.Encoded m
  tag : dst.Encoded m

theorem Space.key_stable (h : Space l k) : Stable l k l.key :=
  ⟨h.layout.key,h.key,flip h.layout.keyWork,flip h.layout.keyOut⟩

theorem Space.sig_stable (h : Space l k) : Stable l k l.sig :=
  ⟨h.layout.sig,h.signature,flip h.layout.sigWork,flip h.layout.sigOut⟩

theorem Space.pairing (h : Space l k) (d : depth ≤ k.depth) :
    BlsPairingCheck.Frame l.check (stackRegion k.child depth) :=
  h.layout.pairing (Stack.child_valid h.room d)
    (fun p x => h.work p ⟨Stack.child_in h.room d p x.1,x.2⟩)
    (fun p x => h.out p ⟨Stack.child_in h.room d p x.1,x.2⟩)

theorem Space.outside (h : Space l k) (d : depth ≤ k.depth) (w : Within r l.work) :
    (stackRegion k.child depth).Disjoint r :=
  (Stack.child_in h.room d).disjoint w h.work

theorem Space.slot (h : Space l k) {off len : Nat} (fits : off + len ≤ 880) :
    (regionSlice l.work off len).Valid ∧ Within (regionSlice l.work off len) l.work ∧
      (regionSlice l.work off len).Disjoint l.area := by
  have := h.layout.room
  exact ⟨regionSlice_valid _ _ _ h.layout.work (by omega),
    regionSlice_inside _ _ _ h.layout.work (by omega),
    regionSlices_disjoint _ off len 880 (l.work.bytes-880) h.layout.work fits (by omega)⟩

theorem Stable.narrow (h : Stable l k r) (v : s.Valid) (i : Within s r) : Stable l k s :=
  ⟨v,fun p x => h.stack p ⟨x.1,i p x.2⟩,fun p x => h.work p ⟨x.1,i p x.2⟩,
    fun p x => h.out p ⟨x.1,i p x.2⟩⟩

theorem Effect.refl (l : Layout) (k : Stack) (m : Arm64.Memory) : Effect l k m m :=
  ⟨.refl _,fun _ _ _ _ => rfl⟩

theorem Effect.trans (a : Effect l k m n) (b : Effect l k n u) : Effect l k m u :=
  ⟨a.access.trans b.access,fun p w o s => (b.frame p w o s).trans (a.frame p w o s)⟩

theorem Effect.keep (h : Effect l k m n) (v : Stable l k r) : Unchanged m n r :=
  fun p x => h.frame p (fun w => v.work p ⟨w,x⟩) (fun o => v.out p ⟨o,x⟩)
    (fun a => v.stack p ⟨a,x⟩)

theorem Contents.keep (c : Contents l msg dst m) (g : Arguments l k msg dst)
    (h : Effect l k m n) : Contents l msg dst n :=
  ⟨msg.keep c.message (h.keep g.message),dst.keep c.tag (h.keep g.tag)⟩

theorem Effect.hash {phase : BlsHashToG2Point.Phase} (h : Space l k) (d : depth ≤ k.depth)
    (f : Footprint l.hash k.child depth m n phase) : Effect l k m n :=
  ⟨f.access,fun p w _ s => f.frame p (fun x => w (h.layout.area_in p x))
    (fun x => s (Stack.child_in h.room d p x))
    (fun _ x => w ((h.slot (off := 584) (len := 288) (by decide)).2.1 p x))⟩

#print axioms Space.key_stable
#print axioms Space.sig_stable
#print axioms Space.pairing
#print axioms Space.outside
#print axioms Space.slot
#print axioms Stable.narrow
#print axioms Effect.refl
#print axioms Effect.trans
#print axioms Effect.keep
#print axioms Contents.keep
#print axioms Effect.hash

end Crypto.BlsCoreVerifyPoint
