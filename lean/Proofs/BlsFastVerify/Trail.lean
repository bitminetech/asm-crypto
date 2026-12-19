import Proofs.BlsFastVerify.Layout
import Proofs.BlsCoreVerify.Protection
import Proofs.BlsHashToG2Point.Whole

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

namespace Crypto.BlsFastVerify

open Crypto.Baseline (Address Region)
open Crypto.BlsAggregateKeys (Header)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.BlsVerify (Nested)
open Crypto.BlsPairingCheck (outside_store)
open Crypto.BlsCoreVerify (wire)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

variable {l : Layout} {k j : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m n u : Arm64.Memory} {depth : Nat}

def saved (k : Stack) := regionSlice k.localFrame 192 (k.own-192)

theorem saved_local (h : k.fits) (room : 192 ≤ k.own) : Within (saved k) k.localFrame :=
  regionSlice_inside _ _ _ (Stack.local_valid h) (by change _ ≤ k.own;omega)

theorem temps_saved (h : k.fits) (room : 192 ≤ k.own) : (temporaries k).Disjoint (saved k) := by
  have eq : regionSlice k.localFrame 0 192 = temporaries k := by
    simp [regionSlice,temporaries,Stack.localFrame,Stack.body,HMACSHA256.stackRegion]
  rw [← eq]
  exact regionSlices_disjoint _ _ _ _ _ (Stack.local_valid h) (by decide) (by change _ ≤ k.own;omega)

abbrev Effect (l : Layout) (k : Stack) := BlsCoreVerify.Effect (l.core k) k

structure Trail (l : Layout) (k : Stack) (m n : Arm64.Memory) : Prop extends Effect l k m n where
  save : Unchanged m n (saved k)

theorem Trail.refl (l : Layout) (k : Stack) (m : Arm64.Memory) : Trail l k m m :=
  ⟨.refl _ _ _,fun _ _ => rfl⟩

theorem Trail.trans (x : Trail l k m n) (y : Trail l k n u) : Trail l k m u :=
  ⟨x.toEffect.trans y.toEffect,fun p hit => (y.save p hit).trans (x.save p hit)⟩

theorem Trail.clear (v : Space l k msg dst) (m : Arm64.Memory) :
    Trail l k m (m.write64 l.valid 0) := by
  refine ⟨⟨.store _ _ _,fun p _ o _ => outside_store _ _ v.valid.out p o⟩,?_⟩
  exact fun p x => outside_store _ _ v.valid.out p
    (fun o => v.out p ⟨Stack.local_in v.room p (saved_local v.room v.localSize p x),o⟩)

theorem Trail.worker (v : Space l k msg dst) (g : Nested k j)
    (e : BlsCoreVerify.Effect (l.core k) j m n) : Trail l k m n := by
  refine ⟨⟨e.access,fun p a b c => e.frame p a b (fun h => c (g.inside v.room p h))⟩,?_⟩
  intro p hit
  have localHit := saved_local v.room v.localSize p hit
  have full := Stack.local_in v.room p localHit
  apply e.frame p (fun w => v.work p ⟨full,w⟩) (fun w => v.out p ⟨full,w⟩)
  unfold Stack.full
  rw [g.sp]
  exact fun x => Stack.child_local v.room g.depth p ⟨x,localHit⟩

structure Contents (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (m : Arm64.Memory) : Prop where
  header : Header.read m l.keys.base = l.keys
  message : msg.Encoded m
  tag : dst.Encoded m

theorem Space.list_stable (v : Space l k msg dst) : BlsCoreVerify.Stable (l.core k) k l.keys.region :=
  ⟨v.valid.keys.valid,v.keys,fun p h => v.valid.keyWork p ⟨h.2,h.1⟩,fun p h => v.valid.keyOut p ⟨h.2,h.1⟩⟩

theorem Space.keys_eq (v : Space l k msg dst) (h : Effect l k m n) : l.keys.keys n = l.keys.keys m :=
  v.valid.keys.keys_eq (h.keep v.list_stable)

theorem Space.wire_eq (v : Space l k msg dst) (h : Effect l k m n) :
    wire (l.core k) n = wire (l.core k) m := by
  have stable : BlsCoreVerify.Stable (l.core k) k l.sig :=
    ⟨v.valid.sig,v.signature,fun p u => v.valid.sigWork p ⟨u.2,u.1⟩,fun p u => v.valid.sigOut p ⟨u.2,u.1⟩⟩
  apply Vector.ext
  intro i hi
  simp only [wire,BlsG2Uncompress.ARM64.readMemoryBytes,Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (h.keep stable _
    (caller_region_contains_offset _ v.valid.sig i hi)))

theorem Contents.keep (c : Contents l msg dst m) (v : Space l k msg dst) (e : Effect l k m n) :
    Contents l msg dst n :=
  ⟨(v.valid.keys.read_eq (e.keep v.list_stable)).trans c.header,
    msg.keep c.message (e.keep v.message),dst.keep c.tag (e.keep v.tag)⟩

#print axioms saved_local
#print axioms temps_saved
#print axioms Trail.refl
#print axioms Trail.trans
#print axioms Trail.clear
#print axioms Trail.worker
#print axioms Space.list_stable
#print axioms Space.keys_eq
#print axioms Space.wire_eq
#print axioms Contents.keep

end Crypto.BlsFastVerify
