import Proofs.BlsHashToG2Point.Layout
import Proofs.BlsPairingCheck.Layout
import Reference.BlsCoreVerifyPoint

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsCoreVerifyPoint

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (Within Unchanged aligned_plus flip)
open EthLib.Cryptography.Bls.Signatures (DST)

structure Layout where
  point : Word
  msg : ByteArray
  signature : Word
  work : Region
  valid : Word

def Layout.key (l : Layout) : Region := ⟨l.point,144⟩
def Layout.sig (l : Layout) : Region := ⟨l.signature,96⟩
def Layout.out (l : Layout) : Region := ⟨l.valid,8⟩
def Layout.g (l : Layout) := l.work.base + 8#64
def Layout.r (l : Layout) := l.work.base + 152#64
def Layout.neg (l : Layout) := l.work.base + 440#64
def Layout.q (l : Layout) := l.work.base + 584#64
def Layout.area (l : Layout) := regionSlice l.work 880 (l.work.bytes-880)
def Layout.hash (l : Layout) : BlsHashToG2Point.Layout := ⟨l.area,l.q,l.msg,DST⟩
def Layout.check (l : Layout) : BlsPairingCheck.Layout := ⟨l.work.base,l.area.base,l.valid,2⟩

structure Layout.Valid (l : Layout) : Prop where
  key : l.key.Valid
  sig : l.sig.Valid
  work : l.work.Valid
  out : l.out.Valid
  capacity : 8184 + l.msg.size ≤ l.work.bytes
  keyAligned : l.point.toNat % 8 = 0
  sigAligned : l.signature.toNat % 8 = 0
  workAligned : l.work.base.toNat % 8 = 0
  validAligned : l.valid.toNat % 8 = 0
  keyWork : l.key.Disjoint l.work
  sigWork : l.sig.Disjoint l.work
  keyOut : l.key.Disjoint l.out
  sigOut : l.sig.Disjoint l.out
  separate : l.work.Disjoint l.out
  domain : BlsXmd.HashDomain l.msg DST

variable {l : Layout} {stack : Region} (v : l.Valid)
include v

theorem Layout.Valid.room : 880 + 4608 ≤ l.work.bytes := by
  have := v.capacity
  omega

theorem Layout.Valid.area : l.area.Valid :=
  regionSlice_valid _ 880 _ v.work (by have := v.room; omega)

theorem Layout.Valid.area_in : Within l.area l.work :=
  regionSlice_inside _ 880 _ v.work (by have := v.room; omega)

theorem Layout.Valid.check_in : Within l.check.input l.work := by
  intro p h
  have := v.room
  change l.work.base.toNat ≤ p.toNat ∧ p.toNat < l.work.base.toNat + 872 at h
  exact ⟨h.1,by omega⟩

theorem Layout.Valid.scratch_in : Within l.check.scratch l.work :=
  regionSlice_inside _ 880 4608 v.work v.room

theorem Layout.Valid.check_valid : l.check.input.Valid := by
  change l.work.base.toNat + 872 ≤ 2^64
  have := v.room
  have h := v.work
  unfold Region.Valid at h
  omega

theorem Layout.Valid.check_sep : l.check.input.Disjoint l.area := by
  have d := regionSlices_disjoint _ 0 872 880 (l.work.bytes-880) v.work
    (by decide) (by have := v.room; omega)
  simp only [regionSlice,BitVec.add_zero] at d
  exact d

theorem Layout.Valid.scratch_sep : l.check.input.Disjoint l.check.scratch := by
  have d := regionSlices_disjoint _ 0 872 880 4608 v.work (by decide) v.room
  simp only [regionSlice,BitVec.add_zero] at d
  exact d

theorem Layout.Valid.hash : l.hash.Valid := by
  have room := v.room
  have sep := regionSlices_disjoint _ 584 288 880 (l.work.bytes-880) v.work
    (by decide) (by omega)
  refine ⟨v.area,regionSlice_valid _ 584 288 v.work (by omega),Or.inl (flip sep),
    aligned_plus v.workAligned (n := 880) (by decide),
    aligned_plus v.workAligned (n := 584) (by decide),?_,v.domain⟩
  change 4088 + l.msg.size + DST.size ≤ l.work.bytes - 880
  have len : DST.size = 43 := by decide +kernel
  have := v.capacity
  omega

theorem Layout.Valid.pairing (hs : stack.Valid) (hw : stack.Disjoint l.work)
    (ho : stack.Disjoint l.out) : BlsPairingCheck.Frame l.check stack :=
  ⟨v.check_valid,regionSlice_valid _ 880 4608 v.work v.room,v.out,hs,v.scratch_sep,
   fun p h => v.separate p ⟨v.check_in p h.1,h.2⟩,
   fun p h => v.separate p ⟨v.scratch_in p h.2,h.1⟩,
   fun p h => hw p ⟨h.1,v.check_in p h.2⟩,
   fun p h => hw p ⟨h.1,v.scratch_in p h.2⟩,
   ho,v.workAligned,aligned_plus v.workAligned (n := 880) (by decide),v.validAligned⟩

#print axioms Layout.Valid.room
#print axioms Layout.Valid.area
#print axioms Layout.Valid.area_in
#print axioms Layout.Valid.check_in
#print axioms Layout.Valid.scratch_in
#print axioms Layout.Valid.check_valid
#print axioms Layout.Valid.check_sep
#print axioms Layout.Valid.scratch_sep
#print axioms Layout.Valid.hash
#print axioms Layout.Valid.pairing

end Crypto.BlsCoreVerifyPoint
