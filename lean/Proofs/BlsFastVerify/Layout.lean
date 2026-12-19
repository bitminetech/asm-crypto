import Proofs.BlsFastVerify.Agreement
import Proofs.BlsAggregateKeys.KeyList
import Proofs.BlsVerify.Layout

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

namespace Crypto.BlsFastVerify

open Crypto.Baseline (Address Region)
open Crypto.BlsAggregateKeys (Header)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsMillerLoop (Stack Within aligned_plus)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.BlsVerify (Nested)

structure Layout where
  keys : Header
  msg : ByteArray
  signature : Address
  work : Region
  valid : Address

def point (k : Stack) : Region := ⟨k.body,144⟩
def encoded (k : Stack) := regionSlice k.localFrame 144 48
def temporaries (k : Stack) : Region := ⟨k.body,192⟩

def Layout.core (l : Layout) (k : Stack) : BlsCoreVerify.Layout :=
  ⟨(encoded k).base,l.msg,l.signature,l.work,l.valid⟩

def Layout.out (l : Layout) : Region := ⟨l.valid,8⟩
def Layout.sig (l : Layout) : Region := ⟨l.signature,96⟩
def Layout.hash (l : Layout) : BlsHashToG2Point.Layout :=
  ⟨regionSlice l.work 880 (l.work.bytes-880),l.work.base + 584#64,l.msg,DST⟩

structure Layout.Valid (l : Layout) : Prop where
  keys : l.keys.Valid
  sig : l.sig.Valid
  work : l.work.Valid
  out : l.out.Valid
  capacity : 8184 + l.msg.size ≤ l.work.bytes
  sigAligned : l.signature.toNat % 8 = 0
  workAligned : l.work.base.toNat % 8 = 0
  validAligned : l.valid.toNat % 8 = 0
  keyWork : l.keys.region.Disjoint l.work
  sigWork : l.sig.Disjoint l.work
  keyOut : l.keys.region.Disjoint l.out
  sigOut : l.sig.Disjoint l.out
  separate : l.work.Disjoint l.out
  domain : BlsXmd.HashDomain l.msg DST

structure Space (l : Layout) (k : Stack) (msg : Input l.hash l.msg) (dst : Input l.hash DST) : Prop where
  valid : l.Valid
  room : k.fits
  localSize : 192 ≤ k.own
  aligned : k.body.toNat % 8 = 0
  keys : k.full.Disjoint l.keys.region
  signature : k.full.Disjoint l.sig
  work : k.full.Disjoint l.work
  out : k.full.Disjoint l.out
  message : BlsCoreVerify.Stable (l.core k) k msg.region
  tag : BlsCoreVerify.Stable (l.core k) k dst.region

variable {l : Layout} {k j : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}

namespace Space
variable (v : Space l k msg dst)
include v

theorem point_valid : (point k).Valid := by
  have h := regionSlice_valid k.localFrame 0 144 (Stack.local_valid v.room)
    (by change 0 + 144 ≤ k.own; have := v.localSize; omega)
  simpa only [point,regionSlice,Stack.localFrame,Crypto.HMACSHA256.stackRegion,Stack.body,
    BitVec.add_zero] using h

theorem encoded_valid : (encoded k).Valid :=
  regionSlice_valid k.localFrame 144 48 (Stack.local_valid v.room) v.localSize

theorem encoded_local : Within (encoded k) k.localFrame :=
  regionSlice_inside k.localFrame 144 48 (Stack.local_valid v.room) v.localSize

theorem encoded_in : Within (encoded k) k.full :=
  fun p h => Stack.local_in v.room p (v.encoded_local p h)

theorem point_encoded : (point k).Disjoint (encoded k) := by
  have h := regionSlices_disjoint k.localFrame 0 144 144 48 (Stack.local_valid v.room)
    (by decide) v.localSize
  simpa only [point,encoded,regionSlice,Stack.localFrame,Crypto.HMACSHA256.stackRegion,Stack.body,
    BitVec.add_zero] using h

theorem core_valid : (l.core k).Valid :=
  ⟨v.encoded_valid,v.valid.sig,v.valid.work,v.valid.out,v.valid.capacity,
    aligned_plus v.aligned (n := 144) (by decide),v.valid.sigAligned,v.valid.workAligned,
    v.valid.validAligned,fun p h => v.work p ⟨v.encoded_in p h.1,h.2⟩,
    v.valid.sigWork,fun p h => v.out p ⟨v.encoded_in p h.1,h.2⟩,
    v.valid.sigOut,v.valid.separate,v.valid.domain⟩

theorem worker (g : Nested k j) :
    BlsCoreVerify.Arguments (l.core k) j msg dst := by
  have i := g.inside v.room
  refine ⟨⟨v.core_valid,g.room v.room,?_,fun p h => v.signature p ⟨i p h.1,h.2⟩,
    fun p h => v.work p ⟨i p h.1,h.2⟩,fun p h => v.out p ⟨i p h.1,h.2⟩⟩,
    {v.message with stack := fun p h => v.message.stack p ⟨i p h.1,h.2⟩},
    {v.tag with stack := fun p h => v.tag.stack p ⟨i p h.1,h.2⟩}⟩
  unfold Stack.full
  rw [g.sp]
  exact fun p h => Stack.child_local v.room g.depth p ⟨h.1,v.encoded_local p h.2⟩

end Space

open Space

#print axioms point_valid
#print axioms encoded_valid
#print axioms encoded_local
#print axioms encoded_in
#print axioms point_encoded
#print axioms core_valid
#print axioms worker

end Crypto.BlsFastVerify
