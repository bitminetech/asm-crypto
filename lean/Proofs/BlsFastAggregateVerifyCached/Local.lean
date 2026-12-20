import Proofs.BlsFastAggregateVerifyCached.Clear

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.Baseline (Address Region)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsPairingCheck (outside_store)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open EthLib.Cryptography.Bls.Signatures (DST)

variable {l : Layout} {k : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m n u : Arm64.Memory} {len off : Nat}

def chunk (k : Stack) (len : Nat) : Region := ⟨k.body,len⟩

structure Local (k : Stack) (len : Nat) (m n : Arm64.Memory) : Prop where
  access : Retained m n
  outside : ∀ p, ¬(chunk k len).Contains p → n.cells p = m.cells p

theorem Local.refl (k : Stack) (len : Nat) (m : Arm64.Memory) : Local k len m m :=
  ⟨.refl _,fun _ _ => rfl⟩

theorem Local.trans (a : Local k len m n) (b : Local k len n u) : Local k len m u :=
  ⟨a.access.trans b.access,fun p h => (b.outside p h).trans (a.outside p h)⟩

theorem Local.put (a : Local k len m n) (v : Space l k msg dst)
    (room : len ≤ k.own) (fits : off + 8 ≤ len) (w : Address) :
    Local k len m (n.write64 (k.body + BitVec.ofNat 64 off) w) := by
  have valid : (chunk k len).Valid := by
    have h := v.local_valid
    change k.body.toNat + k.own ≤ 2^64 at h
    change k.body.toNat + len ≤ 2^64
    omega
  exact a.trans ⟨.store _ _ _,fun p hp =>
    outside_store _ _ (regionSlice_valid _ _ _ valid fits) p
      (fun y => hp (regionSlice_inside _ _ _ valid fits p y))⟩

theorem Local.frame (a : Local k len m n) (room : len ≤ k.own) (fit : k.fits) :
    Frame k m n := by
  refine ⟨a.access,fun p h => a.outside p (fun y => h (Stack.local_in fit p ?_))⟩
  change k.body.toNat ≤ p.toNat ∧ p.toNat < k.body.toNat + len at y
  change k.body.toNat ≤ p.toNat ∧ p.toNat < k.body.toNat + k.own
  omega

theorem Local.saved (a : Local k len m n) (v : Space l k msg dst)
    {start size : Nat} (room : start + size ≤ k.own) (le : len ≤ start) :
    Unchanged m n (regionSlice k.localFrame start size) := by
  intro p hp
  apply a.outside p
  have h := regionSlices_disjoint k.localFrame 0 len start size v.local_valid (by omega) room
  intro y
  apply h p
  refine ⟨?_,hp⟩
  simpa [chunk,regionSlice,Stack.localFrame,Stack.body,Crypto.HMACSHA256.stackRegion] using y

theorem Frame.trans (a : Frame k m n) (b : Frame k n u) : Frame k m u :=
  ⟨a.access.trans b.access,fun p h => (b.outside p h).trans (a.outside p h)⟩

#print axioms Local.refl
#print axioms Local.trans
#print axioms Local.put
#print axioms Local.frame
#print axioms Local.saved
#print axioms Frame.trans

end Crypto.BlsFastAggregateVerifyCached
