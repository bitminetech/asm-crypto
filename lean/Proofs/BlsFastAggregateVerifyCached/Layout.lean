import Proofs.BlsFastAggregateVerifyCached.Table
import Proofs.BlsCoreVerifyPoint.Frame
import Proofs.BlsHashToG2Point.Packet

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsFastAggregateVerify (required)
open Crypto.BlsHashToG2Point (Input Retained)

structure Layout where
  table : Table
  msg : ByteArray
  signature : Address
  scratch : Region
  output : Address

namespace Layout
variable (l : Layout)

def out : Region := ⟨l.output,8⟩
def sig : Region := ⟨l.signature,96⟩
def work := regionSlice l.scratch 8 (l.scratch.bytes-8)
def core (k : Stack) : BlsCoreVerifyPoint.Layout := ⟨k.body,l.msg,l.signature,l.work,l.output⟩
def hash := (BlsCoreVerifyPoint.Layout.mk 0 l.msg l.signature l.work l.output).hash
def fits := required l.msg ≤ l.scratch.bytes

structure Valid : Prop where
  table : l.table.Valid
  scratch : l.scratch.Valid
  header : 8 ≤ l.scratch.bytes
  size : l.scratch.bytes < 2^64
  aligned : l.scratch.base.toNat % 8 = 0
  output : l.out.Valid
  outputAligned : l.output.toNat % 8 = 0
  separate : l.scratch.Disjoint l.out
  cacheScratch : l.table.cache.Disjoint l.scratch
  cacheOut : l.table.cache.Disjoint l.out
  indexScratch : l.table.list.Disjoint l.scratch
  indexOut : l.table.list.Disjoint l.out
  keyScratch : ∀ i, l.table.reads i → (l.table.input i).Disjoint l.scratch
  keyOut : ∀ i, l.table.reads i → (l.table.input i).Disjoint l.out
  signature : l.sig.Valid
  sigAligned : l.signature.toNat % 8 = 0
  sigScratch : l.sig.Disjoint l.scratch
  sigCache : l.sig.Disjoint l.table.cache
  sigOut : l.sig.Disjoint l.out
  domain : BlsXmd.HashDomain l.msg DST

variable {l : Layout} (v : l.Valid)
include v

theorem Valid.no_wrap : required l.msg < 2^64 := by
  have a := v.domain.msg
  unfold required
  omega

theorem Valid.work : l.work.Valid :=
  regionSlice_valid _ _ _ v.scratch (by have := v.header; omega)

theorem Valid.inside (p : Address) : l.work.Contains p → l.scratch.Contains p :=
  regionSlice_inside _ _ _ v.scratch (by have := v.header; omega) p

theorem Valid.work_aligned : l.work.base.toNat % 8 = 0 := by
  change (l.scratch.base + 8#64).toNat % 8 = 0
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,v.aligned]
  decide

theorem Valid.header_away : (⟨l.scratch.base,8⟩ : Region).Disjoint l.work := by
  have h := regionSlices_disjoint _ 0 8 8 (l.scratch.bytes-8) v.scratch (by decide)
    (by have := v.header; omega)
  change (⟨l.scratch.base + 0#64,8⟩ : Region).Disjoint l.work at h
  rw [BitVec.add_zero] at h
  exact h

theorem Valid.capacity (h : l.fits) : 8184 + l.msg.size ≤ l.work.bytes := by
  change 8192 + l.msg.size ≤ l.scratch.bytes at h
  change _ ≤ l.scratch.bytes - 8
  have := v.header
  omega


end Layout

variable {l : Layout} {k j : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m n : Arm64.Memory}

structure Stable (l : Layout) (k : Stack) (r : Region) : Prop where
  valid : r.Valid
  stack : k.full.Disjoint r
  scratch : l.scratch.Disjoint r
  out : l.out.Disjoint r
  cache : l.table.cache.Disjoint r

structure Space (l : Layout) (k : Stack) (msg : Input l.hash l.msg) (dst : Input l.hash DST) : Prop where
  valid : l.Valid
  room : k.fits
  localRoom : 288 ≤ k.own
  aligned : k.body.toNat % 8 = 0
  work : k.full.Disjoint l.scratch
  out : k.full.Disjoint l.out
  cache : k.full.Disjoint l.table.cache
  list : k.full.Disjoint l.table.list
  key : ∀ i, l.table.reads i → k.full.Disjoint (l.table.input i)
  sig : k.full.Disjoint l.sig
  message : Stable l k msg.region
  tag : Stable l k dst.region

structure Contents (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (m : Arm64.Memory) : Prop where
  message : msg.Encoded m
  tag : dst.Encoded m
  capacity : m.read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes

theorem Contents.needed (h : Contents l msg dst m) :
    m.read64 (msg.region.base + 16#64) + 8192#64 =
      BitVec.ofNat 64 (required l.msg) := by
  have x : m.read64 (msg.region.base + 16#64) = BitVec.ofNat 64 l.msg.size := h.message.count
  rw [x,required,Nat.add_comm 8192,BitVec.ofNat_add]

theorem shorter (v : l.Valid) {size bound : Address}
    (a : size = BitVec.ofNat 64 l.scratch.bytes) (b : bound = BitVec.ofNat 64 (required l.msg)) :
    size.toNat < bound.toNat ↔ ¬l.fits := by
  rw [a,b,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt v.size,Nat.mod_eq_of_lt v.no_wrap]
  exact not_le.symm



structure Nested (k j : Stack) : Prop where
  sp : j.sp = k.child
  depth : j.size ≤ k.depth

theorem Nested.inside (h : Nested k j) (room : k.fits) : Within j.full k.full := by
  unfold Stack.full
  rw [h.sp]
  exact Stack.child_in room h.depth

theorem Nested.room (h : Nested k j) (room : k.fits) : j.fits := by
  rw [Stack.fits,h.sp]
  exact h.depth.trans (Stack.available room)

theorem Space.local_valid (v : Space l k msg dst) : k.localFrame.Valid :=
  Crypto.HMACSHA256.stackRegion_valid _ _ (le_trans (by unfold Stack.size; omega) v.room)

theorem Space.point_in (v : Space l k msg dst) : Within (l.core k).key k.localFrame := by
  intro p h
  change k.body.toNat ≤ p.toNat ∧ p.toNat < k.body.toNat + 144 at h
  change k.body.toNat ≤ p.toNat ∧ p.toNat < k.body.toNat + k.own
  have := v.localRoom
  omega

theorem Space.core (v : Space l k msg dst) (fit : l.fits) (g : Nested k j) :
    BlsCoreVerifyPoint.Space (l.core k) j := by
  have x : (l.core k).key.Valid := by
    have a := v.local_valid
    change k.body.toNat + k.own ≤ 2^64 at a
    change k.body.toNat + 144 ≤ 2^64
    have := v.localRoom
    omega
  have inStack : Within (l.core k).key k.full := fun p h =>
    Stack.local_in v.room p (v.point_in p h)
  have key : j.full.Disjoint (l.core k).key := by
    unfold Stack.full
    rw [g.sp]
    exact fun p h => Stack.child_local v.room g.depth p ⟨h.1,v.point_in p h.2⟩
  have w := v.valid
  exact ⟨⟨x,w.signature,w.work,w.output,w.capacity fit,v.aligned,w.sigAligned,w.work_aligned,
    w.outputAligned,fun p h => v.work p ⟨inStack p h.1,w.inside p h.2⟩,
    fun p h => w.sigScratch p ⟨h.1,w.inside p h.2⟩,fun p h => v.out p ⟨inStack p h.1,h.2⟩,
    w.sigOut,fun p h => w.separate p ⟨w.inside p h.1,h.2⟩,w.domain⟩,g.room v.room,key,
    fun p h => v.sig p ⟨g.inside v.room p h.1,h.2⟩,
    fun p h => v.work p ⟨g.inside v.room p h.1,w.inside p h.2⟩,
    fun p h => v.out p ⟨g.inside v.room p h.1,h.2⟩⟩

theorem Stable.core {r : Region} (v : Stable l k r) (w : l.Valid) (room : k.fits) (g : Nested k j) :
    BlsCoreVerifyPoint.Stable (l.core k) j r :=
  ⟨v.valid,fun p h => v.stack p ⟨g.inside room p h.1,h.2⟩,
    fun p h => v.scratch p ⟨w.inside p h.1,h.2⟩,v.out⟩

theorem Space.arguments (v : Space l k msg dst) (fit : l.fits) (g : Nested k j) :
    BlsCoreVerifyPoint.Arguments (l.core k) j msg dst :=
  ⟨v.core fit g,v.message.core v.valid v.room g,v.tag.core v.valid v.room g⟩

#print axioms Layout.Valid.no_wrap
#print axioms Layout.Valid.work
#print axioms Layout.Valid.inside
#print axioms Layout.Valid.work_aligned
#print axioms Layout.Valid.header_away
#print axioms Layout.Valid.capacity
#print axioms Contents.needed
#print axioms shorter
#print axioms Nested.inside
#print axioms Nested.room
#print axioms Space.local_valid
#print axioms Space.point_in
#print axioms Space.core
#print axioms Stable.core
#print axioms Space.arguments

end Crypto.BlsFastAggregateVerifyCached
