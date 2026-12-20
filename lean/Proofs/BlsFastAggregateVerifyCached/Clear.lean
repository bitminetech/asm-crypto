import Proofs.BlsFastAggregateVerifyCached.Answer

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.Baseline (Address Region)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsPairingCheck (outside_store read_stored)
open EthLib.Cryptography.Bls.Signatures (DST)

variable {l : Layout} {k : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m n : Arm64.Memory} {keys : KeyTable} {old : Cache}

theorem Table.Valid.zero_length {t : Table} (h : t.Valid) :
    BitVec.ofNat 64 t.indices.length = 0#64 ↔ t.indices = [] := by
  constructor
  · intro z
    have e := congrArg BitVec.toNat z
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.small.2] at e
    exact List.length_eq_zero_iff.mp e
  · intro z
    rw [z]
    rfl

theorem Space.clear (v : Space l k msg dst) (m : Arm64.Memory) :
    Effect l k m (m.write64 l.output 0) :=
  ⟨.store _ _ _,fun p _ _ ho _ => outside_store _ _ v.valid.output p ho⟩

theorem Layout.Valid.clear_table (v : l.Valid) (e : l.table.Encoding keys old m) :
    l.table.Encoding keys old (m.write64 l.output 0) := by
  have w := v.table
  apply e.keep w
  · exact fun p x => outside_store _ _ v.output p (fun y => v.indexOut p ⟨x,y⟩)
  · exact fun p x => outside_store _ _ v.output p (fun y => v.cacheOut p ⟨w.header_in p x,y⟩)
  · rintro p ⟨i,hi,x⟩
    exact outside_store _ _ v.output p (fun y => v.keyOut i hi p ⟨x,y⟩)
  · intro i hi
    rw [← e.slot _ hi]
    exact w.entry_eq hi fun p x => outside_store _ _ v.output p
      (fun y => v.cacheOut p ⟨w.slot_inside hi p x,y⟩)

theorem Frame.empty_result (f : Frame k m n) (v : Space l k msg dst)
    (fit : l.fits) (empty : l.table.indices = []) :
    Answer l k m (n.write64 l.output 0) 0 := by
  apply zero_answer fit ((f.effect l).trans (v.clear n)) _ (read_stored _ _ _)
  · intro p h
    rw [accumulated,empty,aggregate] at h
    cases h
    rfl
  · intro i hi
    rw [traversed,empty,visit]
    apply v.valid.table.entry_eq hi
    intro p x
    have c := v.valid.table.slot_inside hi p x
    exact (outside_store n 0 v.valid.output p (fun y => v.valid.cacheOut p ⟨c,y⟩)).trans
      (f.outside p (fun y => v.cache p ⟨y,c⟩))

theorem Effect.stable (e : Effect l k m n) (v : Space l k msg dst) {r : Region}
    (safe : Stable l k r) : ∀ p, r.Contains p → n.cells p = m.cells p := by
  intro p hp
  refine e.frame p (fun x => safe.stack p ⟨x,hp⟩) ?_ (fun x => safe.out p ⟨x,hp⟩)
    (fun x => safe.scratch p ⟨v.valid.inside p x,hp⟩)
  rintro ⟨i,hi,x⟩
  exact safe.cache p ⟨v.valid.table.slot_inside hi.2 p x,hp⟩

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

theorem Effect.wire_eq (e : Effect l k m n) (v : Space l k msg dst) :
    BlsCoreVerifyPoint.wire (l.core k) n = BlsCoreVerifyPoint.wire (l.core k) m := by
  have safe : Stable l k l.sig :=
    ⟨v.valid.signature,v.sig,fun p x => v.valid.sigScratch p ⟨x.2,x.1⟩,
      fun p x => v.valid.sigOut p ⟨x.2,x.1⟩,fun p x => v.valid.sigCache p ⟨x.2,x.1⟩⟩
  apply Vector.ext
  intro i hi
  simp only [BlsCoreVerifyPoint.wire,BlsG2Uncompress.ARM64.readMemoryBytes,Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (e.stable v safe _
    (caller_region_contains_offset _ v.valid.signature i hi)))

#print axioms Table.Valid.zero_length
#print axioms Space.clear
#print axioms Layout.Valid.clear_table
#print axioms Frame.empty_result
#print axioms Effect.stable
#print axioms Effect.wire_eq

end Crypto.BlsFastAggregateVerifyCached
