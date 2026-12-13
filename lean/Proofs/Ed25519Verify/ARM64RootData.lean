import Proofs.Ed25519Verify.ARM64LocalCursor

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.FePow.ARM64 (fieldAt field_eq_of_cells)
open Crypto.Ed25519.PointEncode.ARM64 (readWords_byte)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.BlsFp12Mul.ARM64 (view)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read8 restricted_read restricted_write)

structure RootRead (scope : BorrowScope) (root : State) (r : Region) : Prop where
  valid : r.Valid
  owns : ∀ p, r.Contains p → scope.protected p
  outside : (localFrame root.sp).Disjoint r
  readable : ∀ p, r.Contains p → root.mem.canRead p 1 = true

structure RootWrite (scope : BorrowScope) (root : State) (r : Region) : Prop where
  valid : r.Valid
  owns : ∀ p, r.Contains p → scope.exclusive p
  outside : (localFrame root.sp).Disjoint r
  writable : ∀ p, r.Contains p → root.mem.canWrite p 1 = true

theorem RootRead.current {base scope root state off r} (given : RootRead scope root r)
    (cur : RootCursor base scope root state off) :
    ∀ p, r.Contains p → state.mem.canRead p 1 = true := by
  intro p hit
  have same := cur.externalCells p (given.owns p hit) (fun h => given.outside p ⟨h, hit⟩)
  refine (canRead_cells_eq state.mem root.mem p 1 ?_).trans (given.readable p hit)
  intro i lt
  have zero : i = 0 := by omega
  simpa only [zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same

theorem RootRead.slice {scope root r} (given : RootRead scope root r) (off len : Nat) (fit : off + len ≤ r.bytes) :
    RootRead scope root (regionSlice r off len) := by
  have small := regionSlice_inside r off len given.valid fit
  exact ⟨regionSlice_valid _ _ _ given.valid fit, fun p h => given.owns p (small p h),
    fun p h => given.outside p ⟨h.1, small p h.2⟩, fun p h => given.readable p (small p h)⟩

theorem RootRead.field {base scope root state off addr}
    (given : RootRead scope root ⟨addr, 32⟩) (cur : RootCursor base scope root state off) :
    fieldAt state addr = fieldAt root addr := by
  apply field_eq_of_cells
  intro i
  have hit := caller_region_contains_offset _ given.valid i.val i.isLt
  exact cur.externalCells _ (given.owns _ hit) (fun work => given.outside _ ⟨work, hit⟩)

theorem RootWrite.current {base scope root state off r} (given : RootWrite scope root r)
    (cur : RootCursor base scope root state off) :
    ∀ p, r.Contains p → state.mem.canWrite p 1 = true := by
  intro p hit
  have same := cur.externalCells p (.inr (given.owns p hit)) (fun h => given.outside p ⟨h, hit⟩)
  refine (canWrite_cells_eq state.mem root.mem p 1 ?_).trans (given.writable p hit)
  intro i lt
  have zero : i = 0 := by omega
  simpa only [zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same

theorem field_byte (s : State) (p : BitVec 64) (i : Fin 32) :
    (fieldAt s p)[i.val].toBitVec = s.mem.read8 (p + BitVec.ofNat 64 i.val) :=
  congrArg UInt8.toBitVec (readWords_byte s.mem p i)

theorem fieldOfBytes {s t : State} {p q : BitVec 64}
    (bytes : ∀ i : Fin 32, s.mem.read8 (p + BitVec.ofNat 64 i.val) =
      t.mem.read8 (q + BitVec.ofNat 64 i.val)) : fieldAt s p = fieldAt t q := by
  apply Vector.ext
  intro i fit
  apply UInt8.toBitVec_inj.mp
  rw [show (fieldAt s p)[i].toBitVec = _ from field_byte s p ⟨i, fit⟩,
    show (fieldAt t q)[i].toBitVec = _ from field_byte t q ⟨i, fit⟩]
  exact bytes ⟨i, fit⟩

theorem view_field (scope : BorrowScope) (s : State) (p : BitVec 64) :
    fieldAt (view scope s) p = fieldAt s p :=
  fieldOfBytes (fun i => restricted_read8 scope s.mem (p + BitVec.ofNat 64 i.val))

theorem view_region_read {scope : BorrowScope} {s : State} {r : Region}
    (valid : r.Valid) (held : ∀ p, r.Contains p → scope.protected p)
    (read : ∀ p, r.Contains p → s.mem.canRead p 1 = true) (off n : Nat) (fit : off + n ≤ r.bytes) :
    (view scope s).mem.canRead (r.base + BitVec.ofNat 64 off) n = true := by
  apply (restricted_read ?_).trans (caller_region_read s.mem r valid read off n fit)
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact held _ (caller_region_contains_offset r valid (off + i) (by omega))

theorem view_region_write {scope : BorrowScope} {s : State} {r : Region}
    (valid : r.Valid) (held : ∀ p, r.Contains p → scope.exclusive p)
    (write : ∀ p, r.Contains p → s.mem.canWrite p 1 = true) (off n : Nat) (fit : off + n ≤ r.bytes) :
    (view scope s).mem.canWrite (r.base + BitVec.ofNat 64 off) n = true := by
  apply (restricted_write ?_).trans (caller_region_write s.mem r valid write off n fit)
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact held _ (caller_region_contains_offset r valid (off + i) (by omega))

end Crypto.Ed25519.Verify.ARM64
