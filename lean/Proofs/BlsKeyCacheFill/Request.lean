import Proofs.BlsKeyCacheFill.Agreement
import Proofs.BlsG1Uncompress.ARMLocalMemory
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.BlsKeyCacheFill
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure Args where
  keys : Address
  firstPtr : Address
  countPtr : Address
  cache : Address

structure Request where
  args : Args
  first : Nat
  count : Nat
  size : Nat
  stride : Nat
  offset : Nat
  capacity : Nat

namespace Request

def read (m : Arm64.Memory) (a : Args) : Request :=
  ⟨a,(m.read64 a.firstPtr).toNat,(m.read64 a.countPtr).toNat,(m.read64 a.cache).toNat,
    (m.read64 (a.cache+8#64)).toNat,(m.read64 (a.cache+16#64)).toNat,(m.read64 (a.cache+24#64)).toNat⟩

def stop (r : Request) := limit r.first r.count r.capacity
def active (r : Request) (i : Nat) := r.first ≤ i ∧ i < r.stop
def firstWord (r : Request) : Region := ⟨r.args.firstPtr,8⟩
def countWord (r : Request) : Region := ⟨r.args.countPtr,8⟩
def header (r : Request) : Region := ⟨r.args.cache,32⟩
def cache (r : Request) : Region := ⟨r.args.cache,r.size⟩
def slot (r : Request) (i : Nat) := regionSlice r.cache (r.offset + 152 * i) 152
def input (r : Request) (i : Nat) : Region := ⟨r.args.keys + BitVec.ofNat 64 (r.stride * i),48⟩
def keyAt (r : Request) (m : Arm64.Memory) (i : Nat) := (readWords m (r.input i).base).bytes
def entryAt (r : Request) (m : Arm64.Memory) (i : Nat) : Entry :=
  let b := (r.slot i).base
  ⟨m.read64 b,(readWords m (b+8#64)).bytes,(readWords m (b+56#64)).bytes,
    (readWords m (b+104#64)).bytes⟩

/-- Borrow just the active slots. Concurrent fills may access other slots. -/
def writable (r : Request) (p : Address) : Prop := ∃ i, r.active i ∧ (r.slot i).Contains p
def fixed (r : Request) (p : Address) : Prop :=
  r.firstWord.Contains p ∨ r.countWord.Contains p ∨ r.header.Contains p
def readable (r : Request) (p : Address) : Prop :=
  r.fixed p ∨ ∃ i, r.active i ∧ (r.input i).Contains p

structure Valid (r : Request) : Prop where
  cacheValid : r.cache.Valid
  firstValid : r.firstWord.Valid
  countValid : r.countWord.Valid
  firstAligned : r.args.firstPtr.toNat % 8 = 0
  countAligned : r.args.countPtr.toNat % 8 = 0
  keysAligned : r.args.keys.toNat % 8 = 0
  cacheAligned : r.args.cache.toNat % 8 = 0
  strideAligned : r.stride % 8 = 0
  offsetAligned : r.offset % 8 = 0
  afterHeader : 32 ≤ r.offset
  fits : r.offset + 152 * r.capacity ≤ r.size
  keyRange : ∀ i, r.active i → r.args.keys.toNat + r.stride * i + 48 ≤ 2^64
  keysApart : ∀ i, r.active i → (r.input i).Disjoint r.cache
  firstApart : r.firstWord.Disjoint r.cache
  countApart : r.countWord.Disjoint r.cache

variable {r : Request} {m n : Arm64.Memory} {i j : Nat}

theorem active.lt (h : r.active i) : i < r.capacity :=
  lt_of_lt_of_le h.2 (Nat.min_le_right _ _)

theorem Valid.slot_fits (v : r.Valid) (hi : r.active i) :
    r.offset + 152 * i + 152 ≤ r.cache.bytes := by
  change _ ≤ r.size
  have := v.fits
  have := hi.lt
  omega

theorem Valid.slot_valid (v : r.Valid) (hi : r.active i) : (r.slot i).Valid :=
  regionSlice_valid _ _ _ v.cacheValid (v.slot_fits hi)

theorem Valid.slot_inside (v : r.Valid) (hi : r.active i) :
    ∀ p, (r.slot i).Contains p → r.cache.Contains p :=
  regionSlice_inside _ _ _ v.cacheValid (v.slot_fits hi)

theorem Valid.separate (v : r.Valid) (hj : r.active j) (lt : i < j) :
    (r.slot i).Disjoint (r.slot j) :=
  regionSlices_disjoint _ _ _ _ _ v.cacheValid (by omega) (v.slot_fits hj)

theorem Valid.header_valid (v : r.Valid) : r.header.Valid := by
  have h := v.cacheValid
  change r.args.cache.toNat + r.size ≤ 2^64 at h
  change r.args.cache.toNat + 32 ≤ 2^64
  have := v.fits
  have := v.afterHeader
  omega

theorem Valid.header_apart (v : r.Valid) (hi : r.active i) :
    r.header.Disjoint (r.slot i) := by
  have eq : r.header = regionSlice r.cache 0 32 := by simp [header, cache, regionSlice]
  rw [eq]
  apply regionSlices_disjoint _ _ _ _ _ v.cacheValid _ (v.slot_fits hi)
  have := v.afterHeader
  omega

theorem Valid.input_valid (v : r.Valid) (hi : r.active i) : (r.input i).Valid := by
  have h := v.keyRange i hi
  change (r.args.keys + BitVec.ofNat 64 (r.stride * i)).toNat + 48 ≤ 2^64
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show r.stride * i < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact h

theorem Valid.input_aligned (v : r.Valid) (i : Nat) : (r.input i).base.toNat % 8 = 0 := by
  change (r.args.keys + BitVec.ofNat 64 (r.stride * i)).toNat % 8 = 0
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,v.keysAligned,
    BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.mul_mod,v.strideAligned]
  simp

theorem Valid.slot_aligned (v : r.Valid) (i : Nat) : (r.slot i).base.toNat % 8 = 0 := by
  change (r.args.cache + BitVec.ofNat 64 (r.offset + 152 * i)).toNat % 8 = 0
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,v.cacheAligned,
    BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod r.offset (152 * i) 8,v.offsetAligned]
  omega

theorem Valid.key_eq (v : r.Valid) (hi : r.active i)
    (same : ∀ p, (r.input i).Contains p → m.cells p = n.cells p) :
    r.keyAt m i = r.keyAt n i := by
  unfold keyAt
  rw [words_of_same_cells (r.input i) (v.input_valid hi) (by change 48 ≤ 48; exact le_rfl) same]

end Request
end Crypto.BlsKeyCacheFill
