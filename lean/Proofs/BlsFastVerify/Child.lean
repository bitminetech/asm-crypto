import Proofs.BlsFastVerify.Protection

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

namespace Crypto.BlsFastVerify

open Crypto.Baseline (Address Region)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside stackRegion)
open EthLib.Cryptography.Bls.Signatures (DST)

variable {l : Layout} {k : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m n : Arm64.Memory} {d : Nat} {r : Region}

theorem point_inside (k : Stack) : Within (point k) (temporaries k) := by
  intro p h
  change k.body.toNat ≤ p.toNat ∧ p.toNat < k.body.toNat + 144 at h
  exact ⟨h.1,lt_of_lt_of_le h.2 (Nat.add_le_add_left (by decide : 144 ≤ 192) _)⟩

theorem Space.temps_local (v : Space l k msg dst) : Within (temporaries k) k.localFrame := by
  have eq : regionSlice k.localFrame 0 192 = temporaries k := by
    simp [regionSlice,temporaries,Stack.localFrame,Stack.body,stackRegion]
  rw [← eq]
  exact regionSlice_inside _ _ _ (Stack.local_valid v.room) v.localSize

theorem Space.encoded_inside (v : Space l k msg dst) : Within (encoded k) (temporaries k) := by
  have eq : regionSlice (temporaries k) 144 48 = encoded k := rfl
  have ok : (temporaries k).Valid := by
    have room := v.localSize
    have fits := Stack.local_valid v.room
    change k.body.toNat + k.own ≤ 2^64 at fits
    change k.body.toNat + 192 ≤ 2^64
    omega
  rw [← eq]
  exact regionSlice_inside _ _ _ ok (by change 144 + 48 ≤ 192; decide)

structure Child (k : Stack) (d : Nat) (r : Region) (m n : Arm64.Memory) : Prop where
  access : Retained m n
  frame : ∀ p, ¬(stackRegion k.child d).Contains p → ¬r.Contains p → n.cells p = m.cells p

theorem Child.keeps (h : Child k d r m n) (v : Space l k msg dst)
    (fits : d ≤ k.depth) (part : Within r (temporaries k)) {b : Region} (sep : k.full.Disjoint b) :
    Unchanged m n b := by
  intro p hit
  exact h.frame p (fun y => sep p ⟨Stack.child_in v.room fits p y,hit⟩)
    (fun y => sep p ⟨Stack.local_in v.room p (v.temps_local p (part p y)),hit⟩)

theorem Child.trail (h : Child k d r m n) (v : Space l k msg dst)
    (fits : d ≤ k.depth) (part : Within r (temporaries k)) : Trail l k m n := by
  refine ⟨⟨h.access,fun p _ _ away => h.frame p (fun y => away (Stack.child_in v.room fits p y))
    (fun y => away (Stack.local_in v.room p (v.temps_local p (part p y))))⟩,?_⟩
  exact fun p x => h.frame p
    (fun y => Stack.child_local v.room fits p ⟨y,saved_local v.room v.localSize p x⟩)
    (fun y => temps_saved v.room v.localSize p ⟨part p y,x⟩)

theorem Child.zero (h : Child k d (point k) m n) (v : Space l k msg dst)
    (fits : d ≤ k.depth) (prior : m.read64 l.valid = 0) : n.read64 l.valid = 0 :=
  (BlsPairingCheck.keep_word (h.keeps v fits (point_inside k) v.out) v.valid.out).trans prior

#print axioms point_inside
#print axioms Space.temps_local
#print axioms Space.encoded_inside
#print axioms Child.keeps
#print axioms Child.trail
#print axioms Child.zero

end Crypto.BlsFastVerify
