import Proofs.Ed25519Verify.X86Cursor

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointMul.X86_64 (pointMulImage textFootprint)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.Ed25519.PointEncode (WellFormed)
open Native (Replay)

theorem EntryInput.multiplyTarget {profile base scope root} (c : EntryInput profile base scope root)
    (slot : MultiplySlot) : canonical (slot.stage.address base) = true := by
  have eq : slot.stage.address base =
      Crypto.Ed25519.Sign.X86_64.Multiply.address (multiplySignBase base) := by
    rw [multiply_rebase]
    cases slot <;> rfl
  rw [eq]
  apply c.frameInput.canonical
  exact .inl (c.multiply.owned _ (.inl ⟨0, by decide +kernel, (BitVec.add_zero _).symm⟩))

theorem EntryInput.readOnlyArg {profile base scope root} (c : EntryInput profile base scope root)
    (dst len : Nat) (bound : dst + len ≤ 1840) (location : Region) (valid : location.Valid)
    (shared : ∀ p, location.Contains p → scope.shared p)
    (read : ∀ p, location.Contains p → c.physical.readable p) :
    MulArgument scope c.physical root (regionSlice (frame root) dst len) location := by
  refine ⟨valid, fun p h => .inl (shared p h), read, ?_, ?_⟩
  · intro p h
    exact c.frameInput.separate p (shared p h.2)
      (c.frameInput.own p (regionSlice_inside _ _ _ c.frameValid (by change _ ≤ 1840; decide) p h.1))
  · intro p h
    exact c.frameInput.separate p (shared p h.2)
      (c.frameInput.own p (regionSlice_inside _ _ _ c.frameValid bound p h.1))

theorem EntryInput.stackArg {profile base scope root} (c : EntryInput profile base scope root)
    (off len dst : Nat) (scratch : 1168 ≤ off) (fit : off+len ≤ 1840)
    (outFit : dst+128 ≤ 1840)
    (separate : (regionSlice (frame root) dst 128).Disjoint (regionSlice (frame root) off len)) :
    MulArgument scope c.physical root (regionSlice (frame root) dst 128) (regionSlice (frame root) off len) := by
  refine ⟨regionSlice_valid _ _ _ c.frameValid fit, ?_, ?_, ?_, separate⟩
  · intro p h
    exact .inr (c.frameInput.own p (regionSlice_inside _ _ _ c.frameValid fit p h))
  · intro p h
    exact c.frameInput.read p (regionSlice_inside _ _ _ c.frameValid fit p h)
  · exact regionSlices_disjoint _ 8 1160 off len c.frameValid scratch fit

set_option maxRecDepth 6000 in
theorem EntryInput.mulSources {profile base scope root s seen} (c : EntryInput profile base scope root)
    (slot : MultiplySlot) (cursor : Cursor base root scope seen s slot.stage.start) :
    MulArgument scope c.physical root (regionSlice (frame root) (1176 + slot.dest) 128) (slot.source base s) ∧
    MulArgument scope c.physical root (regionSlice (frame root) (1176 + slot.dest) 128) (slot.scalar s) := by
  cases slot with
  | basePoint =>
    have sig : MultiplySlot.basePoint.scalar s = regionSlice (signatureRegion root) 32 32 := by
      simp only [MultiplySlot.scalar, regionSlice, signatureRegion, cursor.regs.signature, BitVec.ofNat_eq_ofNat]
    refine ⟨c.readOnlyArg 1304 128 (by decide) _ c.basePointValid c.basePointOwned c.basePointRead, ?_⟩
    rw [sig]
    exact c.readOnlyArg 1304 128 (by decide) _ (regionSlice_valid _ _ _ c.signatureValid (by change _ ≤ 64; decide))
      (fun p h => c.signatureOwned p (regionSlice_inside _ _ _ c.signatureValid (by change _ ≤ 64; decide) p h))
      (fun p h => c.signatureRead p (regionSlice_inside _ _ _ c.signatureValid (by change _ ≤ 64; decide) p h))
  | publicKey =>
    have area (off len : Nat) (fit : off ≤ 616) :
        regionSlice (frame root) (1176+off) len = ⟨s.regs.get .rsp + BitVec.ofNat 64 off, len⟩ := by
      unfold regionSlice frame
      rw [cursor.regs.stack, BitVec.ofNat_add, ← BitVec.add_assoc]
      congr 1
      bv_omega
    have pt : MultiplySlot.publicKey.source base s = regionSlice (frame root) 1176 128 := by
      rw [show 1176 = 1176+0 by decide, area 0 128 (by decide), show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero]
      rfl
    have scalar : MultiplySlot.publicKey.scalar s = regionSlice (frame root) 1624 32 := by
      rw [show 1624 = 1176+448 by decide, area 448 32 (by decide)]
      rfl
    rw [pt, scalar]
    refine ⟨c.stackArg 1176 128 1432 (by decide) (by decide) (by decide) ?_,
      c.stackArg 1624 32 1432 (by decide) (by decide) (by decide) ?_⟩
    · intro p both
      exact regionSlices_disjoint _ 1176 128 1432 128 c.frameValid (by decide) (by change _ ≤ 1840; decide) p both.symm
    · exact regionSlices_disjoint _ 1432 128 1624 32 c.frameValid (by decide) (by change _ ≤ 1840; decide)

def EntryInput.multiplyStage {profile base scope root s seen} (c : EntryInput profile base scope root)
    (slot : MultiplySlot) (cursor : Cursor base root scope seen s slot.stage.start)
    (formed : WellFormed (pointAt (slot.stage.entry s) (slot.source base s).base)) :
    MultiplyStage slot base scope root s (slot.stage.entry s) c.physical := by
  obtain ⟨ran, call⟩ := c.dispatch slot.stage cursor.replay cursor.regs.stack cursor.pc cursor.live (c.multiplyTarget slot)
  have checked := c.mulSources slot cursor
  exact ⟨c.frameInput, call, cursor.regs.stack, c.canonicalContinuation slot.stage,
    transferMultiply c.multiply (cursor.replay.append ran) c.frameInput.separate, checked.1, checked.2, formed⟩

#print axioms EntryInput.mulSources

end Crypto.Ed25519.Verify.X86_64
