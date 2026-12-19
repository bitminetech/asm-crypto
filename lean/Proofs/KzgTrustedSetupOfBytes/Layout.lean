import Proofs.KzgTrustedSetupOfBytes.Slots
import Proofs.KzgTrustedSetupOfBytes.Decode
import Proofs.HMACSHA256.EncodedByteList

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes

open Crypto.Baseline (Region Address)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Reference (ByteList)

/-- The controlled extent is independent of the size word stored in memory. -/
structure Source (data : ByteArray) where
  area : Region
  size : Nat
  offset : Nat
  layout : ByteList.WellFormed ⟨size,offset,data⟩
  valid : area.Valid
  aligned : area.base.toNat % 8 = 0
  extent : size ≤ area.bytes
  representable : size < 2^64

variable {data : ByteArray} {m n : Arm64.Memory}

def Source.Held (s : Source data) (m : Arm64.Memory) :=
  EncodedByteList m s.area.base ⟨s.size,s.offset,data⟩

def Source.item (s : Source data) (width i : Nat) :=
  regionSlice s.area (s.offset + i * width) width

theorem Source.keep {s : Source data} (h : s.Held m) (same : ∀ p, s.area.Contains p →
    n.cells p = m.cells p) : s.Held n :=
  EncodedByteList.preserved h s.layout s.extent s.valid same

theorem Source.fits (s : Source data) {k width : Nat} (size : data.size = k * width) (i : Fin k) :
    s.offset + i.val * width + width ≤ s.area.bytes := by
  obtain ⟨_,_,fit,room⟩ := s.layout
  change s.offset ≤ s.size at fit
  change data.size ≤ s.size - s.offset at room
  have h := Nat.mul_le_mul_right width i.isLt
  rw [Nat.succ_mul] at h
  have := s.extent
  omega

theorem Source.valid_item (s : Source data) {k width : Nat} (size : data.size = k * width) (i : Fin k) :
    (s.item width i.val).Valid :=
  regionSlice_valid _ _ _ s.valid (s.fits size i)

theorem Source.inside (s : Source data) {k width : Nat} (size : data.size = k * width) (i : Fin k) :
    ∀ p, (s.item width i.val).Contains p → s.area.Contains p :=
  regionSlice_inside _ _ _ s.valid (s.fits size i)

theorem Source.bytes {s : Source data} (h : s.Held m) {k width : Nat}
    (size : data.size = k * width) (i : Fin k) (j : Fin width) :
    m.read8 ((s.item width i.val).base + BitVec.ofNat 64 j.val) =
      (block width data i.val)[j.val].toBitVec := by
  have hi : i.val*width+j.val < data.size := by
    have x := Nat.mul_le_mul_right width i.isLt
    rw [Nat.succ_mul] at x
    omega
  rw [block_get data size i j]
  have e := h.bytes ⟨_,hi⟩
  simp only [item,regionSlice,BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc]
  simpa only [getElem!_pos data (i.val*width+j.val) hi] using e

theorem Source.count {s : Source data} (h : s.Held m) :
    (m.read64 (s.area.base + 16#64)).toNat = data.size := by
  have a := s.layout.2.2.2
  change data.size ≤ s.size - s.offset at a
  have := s.representable
  rw [show m.read64 (s.area.base + 16#64) = BitVec.ofNat 64 data.size from h.count,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

structure Layout (v : Input) where
  lagrange : Source v.lagrange
  monomial : Source v.monomial
  second : Source v.second
  out : Address

variable {v : Input}

structure Valid (l : Layout v) : Prop where
  valid : (settings l.out).Valid
  aligned : l.out.toNat % 8 = 0
  lagrange : l.lagrange.area.Disjoint (settings l.out)
  monomial : l.monomial.area.Disjoint (settings l.out)
  second : l.second.area.Disjoint (settings l.out)

structure Contents (l : Layout v) (m : Arm64.Memory) : Prop where
  lagrange : l.lagrange.Held m
  monomial : l.monomial.Held m
  second : l.second.Held m

theorem Contents.keep {l : Layout v} (h : Contents l m) (valid : Valid l)
    (preserved : ∀ a : Region, a.Disjoint (settings l.out) →
      (a = l.lagrange.area ∨ a = l.monomial.area ∨ a = l.second.area) →
      ∀ p, a.Contains p → n.cells p = m.cells p) : Contents l n :=
  ⟨Source.keep h.lagrange (preserved _ valid.lagrange (.inl rfl)),
   Source.keep h.monomial (preserved _ valid.monomial (.inr (.inl rfl))),
   Source.keep h.second (preserved _ valid.second (.inr (.inr rfl)))⟩

#print axioms Source.keep
#print axioms Source.fits
#print axioms Source.valid_item
#print axioms Source.inside
#print axioms Source.bytes
#print axioms Source.count
#print axioms Contents.keep

end Crypto.Kzg.TrustedSetupOfBytes
