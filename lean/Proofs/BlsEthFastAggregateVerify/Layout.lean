import Proofs.BlsFastVerify.Trail
import Reference.BlsEthFastAggregateVerify
import Proofs.BlsHashToG2Point.Room
import Proofs.BlsHashToG2Point.Packet

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 850000

namespace Crypto.BlsEthFastAggregateVerify
open EthLib.Cryptography.Bls.Signatures (DST)

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.BlsXmd.ARM64 (Same)

structure Layout where
  msg : ByteArray
  keys : BlsAggregateKeys.Header
  signature : Address
  scratch : Region
  output : Address

namespace Layout

variable (l : Layout)

def out : Region := ⟨l.output,8⟩
def key := l.keys.base
def pk : Region := l.keys.region
def sig : Region := ⟨l.signature,96⟩
def work := regionSlice l.scratch 8 (l.scratch.bytes-8)
def child : BlsFastVerify.Layout := ⟨l.keys,l.msg,l.signature,l.work,l.output⟩
def fits := required l.msg ≤ l.scratch.bytes
def verifies := l.fits ∧ l.keys.count ≠ 0

structure Valid : Prop where
  scratch : l.scratch.Valid
  header : 8 ≤ l.scratch.bytes
  size : l.scratch.bytes < 2^64
  aligned : l.scratch.base.toNat % 8 = 0
  output : l.out.Valid
  outputAligned : l.output.toNat % 8 = 0
  separate : l.scratch.Disjoint l.out
  key : l.keys.Valid
  keyScratch : l.pk.Disjoint l.scratch
  keyOut : l.pk.Disjoint l.out
  signature : l.sig.Valid
  sigAligned : l.signature.toNat % 8 = 0
  sigScratch : l.sig.Disjoint l.scratch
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


theorem Valid.child (h : l.fits) : l.child.Valid :=
  ⟨v.key,v.signature,v.work,v.output,v.capacity h,v.sigAligned,v.work_aligned,
   v.outputAligned,fun p hit => v.keyScratch p ⟨hit.1,v.inside p hit.2⟩,
   fun p hit => v.sigScratch p ⟨hit.1,v.inside p hit.2⟩,v.keyOut,v.sigOut,
   fun p hit => v.separate p ⟨v.inside p hit.1,hit.2⟩,v.domain⟩

end Layout

open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsXmd.ARM64 (addr)
variable {l : Layout} {msg : Input l.child.hash l.msg} {dst : Input l.child.hash DST}
  {m n : Arm64.Memory} {k j : Stack}

structure Contents (l : Layout) (msg : Input l.child.hash l.msg) (dst : Input l.child.hash DST)
    (m : Arm64.Memory) : Prop extends BlsFastVerify.Contents l.child msg dst m where
  capacity : m.read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes

theorem Contents.count (h : Contents l msg dst m) :
    (m.read64 (l.key + 16#64)).toNat = l.keys.count :=
  congrArg BlsAggregateKeys.Header.count h.header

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


structure Space (l : Layout) (k : Stack) (msg : Input l.child.hash l.msg)
    (dst : Input l.child.hash DST) : Prop where
  valid : l.Valid
  room : k.fits
  key : k.full.Disjoint l.pk
  signature : k.full.Disjoint l.sig
  work : k.full.Disjoint l.scratch
  out : k.full.Disjoint l.out
  message : BlsCoreVerify.Stable (l.child.core k) k msg.region
  tag : BlsCoreVerify.Stable (l.child.core k) k dst.region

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

theorem Space.worker (v : Space l k msg dst) (fit : l.fits) (g : Nested k j)
    (own : 192 ≤ j.own) (align : j.body.toNat % 8 = 0) :
    BlsFastVerify.Space l.child j msg dst := by
  have i := g.inside v.room
  exact ⟨v.valid.child fit,g.room v.room,own,align,
    fun p h => v.key p ⟨i p h.1,h.2⟩,fun p h => v.signature p ⟨i p h.1,h.2⟩,
    fun p h => v.work p ⟨i p h.1,v.valid.inside p h.2⟩,fun p h => v.out p ⟨i p h.1,h.2⟩,
    {v.message with stack := fun p h => v.message.stack p ⟨i p h.1,h.2⟩},
    {v.tag with stack := fun p h => v.tag.stack p ⟨i p h.1,h.2⟩}⟩

#print axioms Layout.Valid.no_wrap
#print axioms Layout.Valid.work
#print axioms Layout.Valid.inside
#print axioms Layout.Valid.work_aligned
#print axioms Layout.Valid.header_away
#print axioms Layout.Valid.capacity
#print axioms Layout.Valid.child
#print axioms Contents.count
#print axioms Contents.needed
#print axioms shorter
#print axioms Nested.inside
#print axioms Nested.room
#print axioms Space.worker

end Crypto.BlsEthFastAggregateVerify
