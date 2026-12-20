import Proofs.BlsFastAggregateVerifyCached.Cache
import Proofs.BlsKeyCacheFill.Comparison

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.BlsKeyCacheFill (Request Entry)

structure Table where
  keys : Address
  list : Region
  start : Nat
  indices : List Nat
  cache : Region
  stride : Nat
  offset : Nat
  count : Nat

namespace Table

variable (t : Table)

def index (n : Nat) := regionSlice t.list (t.start + 8 * n) 8
def slot (i : Nat) := regionSlice t.cache (t.offset + 152 * i) 152
def input (i : Nat) : Region := ⟨t.keys + BitVec.ofNat 64 (t.stride * i),48⟩
def header : Region := ⟨t.cache.base,32⟩
def reads (i : Nat) := i ∈ t.indices ∧ i < t.count
def visited (p : Address) : Prop := ∃ i, t.reads i ∧ (t.slot i).Contains p
def selectedKey (p : Address) : Prop := ∃ i, t.reads i ∧ (t.input i).Contains p

/-- Use the cache-fill address lemmas on the singleton interval [i,i+1).
    Its two pointer fields name the index list header words. -/
def single (i : Nat) : Request :=
  ⟨⟨t.keys,t.list.base+8#64,t.list.base+16#64,t.cache.base⟩,
    i,1,t.cache.bytes,t.stride,t.offset,t.count⟩

def keyAt (m : Arm64.Memory) (i : Nat) := (t.single i).keyAt m i
def entryAt (m : Arm64.Memory) (i : Nat) := (t.single i).entryAt m i

structure Valid : Prop where
  cacheValid : t.cache.Valid
  listValid : t.list.Valid
  listAligned : t.list.base.toNat % 8 = 0
  keysAligned : t.keys.toNat % 8 = 0
  cacheAligned : t.cache.base.toNat % 8 = 0
  startAligned : t.start % 8 = 0
  strideAligned : t.stride % 8 = 0
  offsetAligned : t.offset % 8 = 0
  afterList : 24 ≤ t.start
  afterHeader : 32 ≤ t.offset
  listFits : t.start + 8 * t.indices.length ≤ t.list.bytes
  fits : t.offset + 152 * t.count ≤ t.cache.bytes
  indicesSmall : ∀ i ∈ t.indices, i < 2^64
  keyRange : ∀ i, t.reads i → t.keys.toNat + t.stride * i + 48 ≤ 2^64
  keysApart : ∀ i, t.reads i → (t.input i).Disjoint t.cache
  listApart : t.list.Disjoint t.cache

variable {t : Table} {i j n : Nat}

theorem active (h : i < t.count) : (t.single i).active j ↔ j = i := by
  change i ≤ j ∧ j < min (i+1) t.count ↔ j = i
  omega

theorem slot_address (t : Table) (i : Nat) :
    (t.slot i).base = t.cache.base + BitVec.ofNat 64 t.offset + BitVec.ofNat 64 i * 152#64 :=
  (t.single i).slot_address i

theorem index_address (t : Table) (n : Nat) :
    (t.index n).base = t.list.base + BitVec.ofNat 64 t.start + BitVec.ofNat 64 n * 8#64 := by
  simp [index,regionSlice,Nat.mul_comm 8,BitVec.ofNat_mul,BitVec.ofNat_add,BitVec.add_assoc]

variable (v : t.Valid)
include v

theorem Valid.small : t.count < 2^64 ∧ t.indices.length < 2^64 := by
  have a := v.cacheValid
  have b := v.listValid
  change t.cache.base.toNat + t.cache.bytes ≤ 2^64 at a
  change t.list.base.toNat + t.list.bytes ≤ 2^64 at b
  have := v.fits
  have := v.listFits
  omega

theorem Valid.single (h : t.reads i) : (t.single i).Valid := by
  have a := v.afterList
  have b := v.listFits
  have align (n : Nat) (m : n % 8 = 0) : (t.list.base + BitVec.ofNat 64 n).toNat % 8 = 0 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
      Nat.add_mod,v.listAligned,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),m]
  refine ⟨v.cacheValid,regionSlice_valid _ 8 8 v.listValid (by omega),
    regionSlice_valid _ 16 8 v.listValid (by omega),align 8 rfl,align 16 rfl,v.keysAligned,
    v.cacheAligned,v.strideAligned,v.offsetAligned,v.afterHeader,v.fits,?_,?_,?_,?_⟩
  · intro j hj
    obtain rfl := (active h.2).mp hj
    exact v.keyRange _ h
  · intro j hj
    obtain rfl := (active h.2).mp hj
    exact v.keysApart _ h
  · exact fun p s => v.listApart p ⟨regionSlice_inside _ 8 8 v.listValid (by omega) p s.1,s.2⟩
  · exact fun p s => v.listApart p ⟨regionSlice_inside _ 16 8 v.listValid (by omega) p s.1,s.2⟩

theorem Valid.index_valid (hn : n < t.indices.length) : (t.index n).Valid :=
  regionSlice_valid _ _ _ v.listValid (by have := v.listFits; omega)

theorem Valid.index_inside (hn : n < t.indices.length) (p : Address) :
    (t.index n).Contains p → t.list.Contains p :=
  regionSlice_inside _ _ _ v.listValid (by have := v.listFits; omega) p

theorem Valid.slot_fits (hi : i < t.count) : t.offset + 152 * i + 152 ≤ t.cache.bytes := by
  have := v.fits
  omega

theorem Valid.slot_valid (hi : i < t.count) : (t.slot i).Valid :=
  regionSlice_valid _ _ _ v.cacheValid (v.slot_fits hi)

theorem Valid.slot_inside (hi : i < t.count) (p : Address) :
    (t.slot i).Contains p → t.cache.Contains p :=
  regionSlice_inside _ _ _ v.cacheValid (v.slot_fits hi) p

theorem Valid.disjoint (hi : i < t.count) (hj : j < t.count) (ne : i ≠ j) :
    (t.slot i).Disjoint (t.slot j) := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact regionSlices_disjoint _ _ _ _ _ v.cacheValid (by omega) (v.slot_fits hj)
  · have a : (t.slot j).Disjoint (t.slot i) :=
      regionSlices_disjoint _ _ _ _ _ v.cacheValid (by omega) (v.slot_fits hi)
    exact fun p s => a p ⟨s.2,s.1⟩

#print axioms active
#print axioms slot_address
#print axioms index_address
#print axioms Valid.small
#print axioms Valid.single
#print axioms Valid.index_valid
#print axioms Valid.index_inside
#print axioms Valid.slot_fits
#print axioms Valid.slot_valid
#print axioms Valid.slot_inside
#print axioms Valid.disjoint

end Table

end Crypto.BlsFastAggregateVerifyCached
