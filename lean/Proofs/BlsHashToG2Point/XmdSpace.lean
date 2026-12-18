import Proofs.BlsHashToG2Point.Initialize

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 550000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned
  regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)

variable {l : Layout} {sc : BorrowScope} {top : Address} {saved hash : Nat} {text : Region}

def savedAt (top : Address) (saved : Nat) := top - BitVec.ofNat 64 saved

structure XmdSpace (l : Layout) (top : Address) (saved hash : Nat) : Prop where
  valid : l.Valid
  aligned : top.toNat % 16 = 0
  multiple : saved % 16 = 0
  room : saved + hash ≤ top.toNat
  apart : (stackRegion top (saved+hash)).Disjoint l.work

namespace XmdSpace

theorem upper (top : Address) (saved hash : Nat) :
    regionSlice (stackRegion top (saved+hash)) hash saved = ⟨savedAt top saved,saved⟩ := by
  rw [stackRegion_slice _ _ _ _ (by omega),Nat.add_sub_cancel]
  rfl

theorem lower (top : Address) (saved hash : Nat) :
    regionSlice (stackRegion top (saved+hash)) 0 hash = stackRegion (savedAt top saved) hash := by
  rw [stackRegion_slice _ _ _ _ (by omega),Nat.sub_zero]
  simp only [stackRegion,savedAt,BitVec.ofNat_add,BitVec.sub_sub]

variable (h : XmdSpace l top saved hash)
include h

theorem available : hash ≤ (savedAt top saved).toNat := by
  have room := h.room
  have e := frame_base_end top saved (by omega)
  unfold savedAt
  omega

theorem alignment : (savedAt top saved).toNat % 16 = 0 :=
  stackRegion_aligned top saved h.aligned h.multiple (Nat.le_trans (Nat.le_add_right _ _) h.room)

theorem saves : (⟨savedAt top saved,saved⟩ : Region).Valid :=
  stackRegion_valid top saved (Nat.le_trans (Nat.le_add_right _ _) h.room)

theorem high {p : Address} (hit : (⟨savedAt top saved,saved⟩ : Region).Contains p) :
    (stackRegion top (saved+hash)).Contains p := by
  rw [← upper top saved hash] at hit
  exact regionSlice_inside _ _ _ (stackRegion_valid _ _ h.room)
    (by change hash + saved ≤ saved + hash; omega) _ hit

theorem low {p : Address} (hit : (stackRegion (savedAt top saved) hash).Contains p) :
    (stackRegion top (saved+hash)).Contains p := by
  rw [← lower] at hit
  exact regionSlice_inside _ _ _ (stackRegion_valid _ _ h.room)
    (by change 0 + hash ≤ saved + hash; omega) _ hit

theorem apart_stack :
    (⟨savedAt top saved,saved⟩ : Region).Disjoint (stackRegion (savedAt top saved) hash) := by
  rw [← upper top saved hash,← lower]
  intro p hit
  exact regionSlices_disjoint _ 0 hash hash saved (stackRegion_valid _ _ h.room)
    (by omega) (by change hash+saved ≤ saved+hash;omega) p ⟨hit.2,hit.1⟩

theorem save_area (b : Block) :
    (⟨savedAt top saved,saved⟩ : Region).Disjoint (l.area b) :=
  fun p hit => h.apart p ⟨h.high hit.1,h.valid.inside _ _ hit.2⟩

theorem area_stack (b : Block) :
    (l.area b).Disjoint (stackRegion (savedAt top saved) hash) :=
  fun p hit => h.apart p ⟨h.low hit.2,h.valid.inside _ _ hit.1⟩

theorem input_area {data : ByteArray} (x : Input l data) (b : Block) :
    x.region.Disjoint (l.area b) :=
  fun p hit => x.separate p ⟨hit.1,h.valid.inside _ _ hit.2⟩

end XmdSpace

structure XmdGrants (l : Layout) (sc : BorrowScope) (top : Address) (saved hash : Nat) (text : Region)
    : Prop extends XmdSpace l top saved hash where
  length : ∀ p, (l.area .length).Contains p → sc.shared p
  work : ∀ p, (l.area .xmd).Contains p → sc.exclusive p
  buffer : ∀ p, (l.area .buffer).Contains p → sc.exclusive p
  stack : ∀ p, (stackRegion (savedAt top saved) hash).Contains p → sc.exclusive p
  code : text.Valid
  shared : ∀ p, text.Contains p → sc.shared p
  separate : ∀ p, sc.shared p → ¬sc.exclusive p

theorem XmdGrants.work_code (h : XmdGrants l sc top saved hash text) : (l.area .xmd).Disjoint text :=
  fun p hit => h.separate p (h.shared _ hit.2) (h.work _ hit.1)

theorem XmdGrants.stack_code (h : XmdGrants l sc top saved hash text) :
    (stackRegion (savedAt top saved) hash).Disjoint text :=
  fun p hit => h.separate p (h.shared _ hit.2) (h.stack _ hit.1)

structure Input.Grant {data : ByteArray} (x : Input l data) (sc : BorrowScope)
    (top : Address) (depth : Nat) : Prop where
  aligned : x.region.base.toNat % 8 = 0
  shared : ∀ q, x.region.Contains q → sc.shared q
  stack : x.region.Disjoint (stackRegion top depth)

#print axioms XmdSpace.upper
#print axioms XmdSpace.lower
#print axioms XmdSpace.available
#print axioms XmdSpace.alignment
#print axioms XmdSpace.saves
#print axioms XmdSpace.high
#print axioms XmdSpace.low
#print axioms XmdSpace.apart_stack
#print axioms XmdSpace.save_area
#print axioms XmdSpace.area_stack
#print axioms XmdSpace.input_area
#print axioms XmdGrants.work_code
#print axioms XmdGrants.stack_code

end Crypto.BlsHashToG2Point
