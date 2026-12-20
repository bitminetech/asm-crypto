import Proofs.BlsFastAggregateVerifyCached.Layout
import Proofs.BlsKeyCacheFill.Writeback

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.Table

open Crypto.Baseline (Address Region)
open Crypto.BlsKeyCacheFill (Request Entry Updated compareAt)
open Crypto.BlsKeyCacheFill.Request (word_agrees)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells)

variable {t : Table} {i j : Nat} {m n : Arm64.Memory} {keys : KeyTable} {old : Cache}

structure Encoding (t : Table) (keys : KeyTable) (old : Cache) (m : Arm64.Memory) : Prop where
  listSize : m.read64 t.list.base = BitVec.ofNat 64 t.list.bytes
  start : m.read64 (t.list.base+8#64) = BitVec.ofNat 64 t.start
  length : m.read64 (t.list.base+16#64) = BitVec.ofNat 64 t.indices.length
  indices : ∀ j (hj : j < t.indices.length),
    m.read64 (t.index j).base = BitVec.ofNat 64 t.indices[j]
  cacheSize : m.read64 t.cache.base = BitVec.ofNat 64 t.cache.bytes
  stride : m.read64 (t.cache.base+8#64) = BitVec.ofNat 64 t.stride
  offset : m.read64 (t.cache.base+16#64) = BitVec.ofNat 64 t.offset
  count : m.read64 (t.cache.base+24#64) = BitVec.ofNat 64 t.count
  key : ∀ i, t.reads i → t.keyAt m i = keys i
  slot : ∀ i, i < t.count → t.entryAt m i = old i

theorem Encoding.hit (e : t.Encoding keys old m) (hi : t.reads i) :
    (old i).hit (keys i) ↔ m.read64 (t.slot i).base ≠ 0#64 ∧
      compareAt m (t.slot i).base (t.input i).base = 0#64 := by
  rw [← e.slot i hi.2,← e.key i hi]
  exact (t.single i).hit_iff m i

theorem Valid.header (v : t.Valid) : t.header.Valid := by
  have a := v.cacheValid
  change t.cache.base.toNat + t.cache.bytes ≤ 2^64 at a
  change t.cache.base.toNat + 32 ≤ 2^64
  have := v.fits
  have := v.afterHeader
  omega

theorem Valid.header_away (v : t.Valid) (hi : i < t.count) :
    t.header.Disjoint (t.slot i) := by
  have eq : t.header = regionSlice t.cache 0 32 := by simp [Table.header,regionSlice]
  rw [eq]
  exact regionSlices_disjoint _ _ _ _ _ v.cacheValid (by have := v.afterHeader; omega)
    (v.slot_fits hi)

theorem Valid.header_in (v : t.Valid) (p : Address) (h : t.header.Contains p) :
    t.cache.Contains p := by
  change t.cache.base.toNat ≤ p.toNat ∧ p.toNat < t.cache.base.toNat + 32 at h
  change t.cache.base.toNat ≤ p.toNat ∧ p.toNat < t.cache.base.toNat + t.cache.bytes
  have := v.fits
  have := v.afterHeader
  omega

theorem Valid.entry_eq (v : t.Valid) {i : Nat} (hi : i < t.count)
    (same : ∀ p, (t.slot i).Contains p → m.cells p = n.cells p) :
    t.entryAt m i = t.entryAt n i := by
  have good := v.slot_valid hi
  have q (off : Nat) (fit : off + 48 ≤ 152) :
      readWords m ((t.slot i).base + BitVec.ofNat 64 off) =
      readWords n ((t.slot i).base + BitVec.ofNat 64 off) :=
    words_of_same_cells (regionSlice (t.slot i) off 48) (regionSlice_valid _ _ _ good fit)
      le_rfl (fun p hit => same p (regionSlice_inside _ _ _ good fit p hit))
  change (let b := (t.slot i).base
          (⟨m.read64 b,(readWords m (b+8#64)).bytes,(readWords m (b+56#64)).bytes,
            (readWords m (b+104#64)).bytes⟩ : Entry)) =
         (let b := (t.slot i).base
          (⟨n.read64 b,(readWords n (b+8#64)).bytes,(readWords n (b+56#64)).bytes,
            (readWords n (b+104#64)).bytes⟩ : Entry))
  dsimp only
  rw [word_agrees good (by change 8 ≤ 152; decide) same,q 8 (by decide),q 56 (by decide),q 104 (by decide)]


theorem Encoding.keep (e : t.Encoding keys old m) (v : t.Valid)
    (list : ∀ p, t.list.Contains p → n.cells p = m.cells p)
    (hdr : ∀ p, t.header.Contains p → n.cells p = m.cells p)
    (ks : ∀ p, t.selectedKey p → n.cells p = m.cells p)
    {new : Cache} (slots : ∀ i, i < t.count → t.entryAt n i = new i) :
    t.Encoding keys new n := by
  have a := v.listFits
  have b := v.afterList
  have l (off : Nat) (fit : off + 8 ≤ t.list.bytes) :
      n.read64 (t.list.base + BitVec.ofNat 64 off) = m.read64 (t.list.base + BitVec.ofNat 64 off) :=
    word_agrees (m := n) (n := m) (area := regionSlice t.list off 8)
      (regionSlice_valid _ _ _ v.listValid fit) le_rfl
      (fun p h => list p (regionSlice_inside _ _ _ v.listValid fit p h))
  have c (off : Nat) (fit : off + 8 ≤ 32) :
      n.read64 (t.cache.base + BitVec.ofNat 64 off) = m.read64 (t.cache.base + BitVec.ofNat 64 off) :=
    word_agrees (m := n) (n := m) (area := regionSlice t.header off 8)
      (regionSlice_valid _ _ _ v.header fit) le_rfl
      (fun p h => hdr p (regionSlice_inside _ _ _ v.header fit p h))
  have l0 := l 0 (by omega)
  have c0 := c 0 (by decide)
  simp only [BitVec.add_zero] at l0 c0
  refine ⟨l0.trans e.listSize,(l 8 (by omega)).trans e.start,(l 16 (by omega)).trans e.length,
    ?_,c0.trans e.cacheSize,(c 8 (by decide)).trans e.stride,(c 16 (by decide)).trans e.offset,
    (c 24 (by decide)).trans e.count,?_,slots⟩
  · intro j hj
    exact (word_agrees (m := n) (n := m) (v.index_valid hj) le_rfl
      (fun p h => list p (v.index_inside hj p h))).trans (e.indices j hj)
  · intro i hi
    exact ((v.single hi).key_eq (m := n) (n := m) ((active hi.2).mpr rfl)
      (fun p h => ks p ⟨i,hi,h⟩)).trans (e.key i hi)

theorem Encoding.update (e : t.Encoding keys old m) (v : t.Valid) (hi : t.reads i)
    {stack : Region} (cache : stack.Disjoint t.cache) (list : stack.Disjoint t.list)
    (inputs : ∀ j, t.reads j → stack.Disjoint (t.input j))
    (u : Updated (t.single i) stack i m n) : t.Encoding keys (updated keys old i) n := by
  apply e.keep v
  · exact fun p hp => u.frame p (fun x => list p ⟨x,hp⟩)
      (fun x => v.listApart p ⟨hp,v.slot_inside hi.2 p x⟩)
  · exact fun p hp => u.frame p (fun x => cache p ⟨x,v.header_in p hp⟩)
      (fun x => v.header_away hi.2 p ⟨hp,x⟩)
  · rintro p ⟨j,hj,hp⟩
    exact u.frame p (fun x => inputs j hj p ⟨x,hp⟩)
      (fun x => v.keysApart j hj p ⟨hp,v.slot_inside hi.2 p x⟩)
  · intro j hj
    by_cases eq : j = i
    · subst j
      rw [updated_same,← e.key _ hi,← e.slot _ hi.2]
      exact u.entry
    rw [updated_other eq,← e.slot _ hj]
    exact v.entry_eq hj fun p hp => u.frame p (fun x => cache p ⟨x,v.slot_inside hj p hp⟩)
      (fun x => v.disjoint hj hi.2 eq p ⟨hp,x⟩)

#print axioms Encoding.hit
#print axioms Valid.header
#print axioms Valid.header_away
#print axioms Valid.header_in
#print axioms Valid.entry_eq
#print axioms Encoding.keep
#print axioms Encoding.update

end Crypto.BlsFastAggregateVerifyCached.Table
