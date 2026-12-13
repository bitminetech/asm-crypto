import Proofs.Ed25519Verify.X86RootMultiply

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointMul.X86_64 (textFootprint)
open Crypto.Ed25519.Sign.X86_64.Encode (CodeResources)
open Crypto.Ed25519.Sub.X86_64 (instructions)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt inputRegion rightRegion wrapperRegion childRegion childBase)

theorem EntryInput.addTarget {profile base scope root} (c : EntryInput profile base scope root) :
    canonical (Stage.add.address base) = true := by
  apply c.frameInput.canonical
  have eq : Crypto.Ed25519.PointMul.X86_64.addBase
      (Crypto.Ed25519.Sign.X86_64.Multiply.address (multiplySignBase base)) = addBase base := by
    rw [multiply_rebase, add_rebase]
  have h : textFootprint (Crypto.Ed25519.Sign.X86_64.Multiply.address (multiplySignBase base)) (addBase base) :=
    .inr (.inl ⟨0, by decide +kernel, by rw [eq, BitVec.add_zero]⟩)
  exact .inl (c.multiply.owned _ h)

theorem EntryInput.encodeTarget {profile base scope root} (c : EntryInput profile base scope root) :
    canonical (Stage.encode.address base) = true := by
  apply c.frameInput.canonical
  have h := c.encode.encoder.fetch 0 (by decide +kernel)
  rwa [encode_rebase, BitVec.add_zero] at h

set_option maxRecDepth 10000 in
theorem EntryInput.negateText {profile base scope root} (c : EntryInput profile base scope root) :
    CodeResources scope c.physical root (negateBase base) instructions := by
  let sb := Crypto.Ed25519.Sign.X86_64.Multiply.address (multiplySignBase base)
  have eq : Crypto.Ed25519.PointMul.X86_64.addBase sb = addBase base := by
    unfold sb
    rw [multiply_rebase, add_rebase]
  have loc : childBase (Crypto.Ed25519.PointMul.X86_64.addBase sb) .sub = negateBase base := by
    rw [eq, negate_link]
  have bytes : Crypto.Ed25519.PointAdd.X86_64.childBytes .sub = instructions := rfl
  have area : childRegion (Crypto.Ed25519.PointMul.X86_64.addBase sb) .sub =
      (⟨negateBase base, byteLength instructions⟩ : Region) := by
    unfold childRegion
    rw [loc, bytes]
  have owns (p : Val) (h : (⟨negateBase base, byteLength instructions⟩ : Region).Contains p) :
      textFootprint sb p := by
    have hit : (childRegion (Crypto.Ed25519.PointMul.X86_64.addBase sb) .sub).Contains p := area.symm ▸ h
    let loc := childRegion (Crypto.Ed25519.PointMul.X86_64.addBase sb) .sub
    have lo : loc.base ≤ p := hit.1
    have number : loc.base.toNat ≤ p.toNat := hit.1
    have bound : (p - loc.base).toNat < loc.bytes := by
      rw [BitVec.toNat_sub_of_le lo]
      have hi := hit.2
      change p.toNat < loc.base.toNat + loc.bytes at hi
      omega
    exact .inr (.inr (.inr (.inl ⟨.sub, (p-loc.base).toNat, bound,
      (Crypto.ARM64.Imported.address_reconstruct loc.base p).symm⟩)))
  have valid : (⟨negateBase base, byteLength instructions⟩ : Region).Valid :=
    area ▸ c.multiply.addFields .sub
  refine { valid := valid, bytes := ?_, owned := fun p h => c.multiply.owned p (owns p h),
           exec := fun p h => c.multiply.executable p (owns p h) }
  have loaded := c.multiply.loaded.addField .sub
  rw [loc, bytes] at loaded
  exact loaded

theorem EntryInput.negateTarget {profile base scope root} (c : EntryInput profile base scope root) (slot : NegateSlot) :
    canonical (slot.stage.address base) = true := by
  apply c.frameInput.canonical
  have eq : slot.stage.address base = negateBase base := by cases slot <;> rfl
  have h := c.negateText.fetch 0 (by decide +kernel)
  rw [eq]
  rwa [BitVec.add_zero] at h

def EntryInput.doNegate {profile base scope root s seen} (c : EntryInput profile base scope root)
    (slot : NegateSlot) (cursor : Cursor base root scope seen s slot.stage.start) :
    NegateStage slot base scope root s (slot.stage.entry s) c.physical := by
  have path := c.dispatch slot.stage cursor.replay cursor.regs.stack cursor.pc cursor.live (c.negateTarget slot)
  exact ⟨c.frameInput, path.2, cursor.regs.stack, c.canonicalContinuation slot.stage,
    transferCode c.negateText (cursor.replay.append path.1) c.frameInput.separate,
    fun p h => .inl (c.multiply.owned p (multiply_rebase base ▸ h))⟩

def EntryInput.doAdd {profile base scope root s seen} (c : EntryInput profile base scope root)
    (cursor : Cursor base root scope seen s Stage.add.start)
    (left : WellFormed (pointAt (Stage.add.entry s) (inputRegion (Stage.add.entry s)).base))
    (right : WellFormed (pointAt (Stage.add.entry s) (rightRegion (Stage.add.entry s)).base)) :
    AddStage base scope root s (Stage.add.entry s) c.physical := by
  have path := c.dispatch .add cursor.replay cursor.regs.stack cursor.pc cursor.live c.addTarget
  exact ⟨c.frameInput, path.2, cursor.regs.stack, c.canonicalContinuation .add,
    transferMultiply c.multiply (cursor.replay.append path.1) c.frameInput.separate, left, right⟩

def EntryInput.doEncode {profile base scope root s seen} (c : EntryInput profile base scope root)
    (cursor : Cursor base root scope seen s Stage.encode.start)
    (formed : WellFormed (Crypto.Ed25519.PointEncode.X86_64.pointAt (Stage.encode.entry s))) :
    EncodeStage base scope root s (Stage.encode.entry s) c.physical := by
  have path := c.dispatch .encode cursor.replay cursor.regs.stack cursor.pc cursor.live c.encodeTarget
  exact ⟨c.frameInput, path.2, cursor.regs.stack, c.canonicalContinuation .encode,
    transferEncode c.encode (cursor.replay.append path.1) c.frameInput.separate, formed⟩

end Crypto.Ed25519.Verify.X86_64
