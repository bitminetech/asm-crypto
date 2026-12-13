import Proofs.Ed25519Verify.X86ZeroFlag
import Proofs.Ed25519Verify.X86RootReturn

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (MemoryEffect)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (savedBase)

def KeepsSaved (root t : Cpu) : Prop :=
  ∀ j < 48, t.mem.read (savedBase root + BitVec.ofNat 64 j) =
    (entered root).mem.read (savedBase root + BitVec.ofNat 64 j)

theorem KeepsSaved.ofFrame {root before after : Cpu} (h : KeepsSaved root before)
    (same : ∀ j < 48, after.mem.read (savedBase root + BitVec.ofNat 64 j) =
      before.mem.read (savedBase root + BitVec.ofNat 64 j)) : KeepsSaved root after :=
  fun j fit => (same j fit).trans (h j fit)

theorem EntryInput.savedMembership {profile base scope root} (c : EntryInput profile base scope root)
    (j : Nat) (fit : j < 48) :
    (regionSlice (frame root) 1792 48).Contains (savedBase root + BitVec.ofNat 64 j) := by
  have eq : regionSlice (frame root) 1792 48 = ⟨savedBase root, 48⟩ :=
    stackRegion_slice (root.regs.get .rsp) 1840 1792 48 (by decide)
  rw [eq]
  exact caller_region_contains_offset _ (eq ▸ regionSlice_valid _ _ _ c.frameValid (by change _ ≤ 1840; decide)) j fit

theorem EntryInput.savedOutside {profile base scope root} (c : EntryInput profile base scope root)
    {off len : Nat} (bound : off + len ≤ 1792) (j : Nat) (fit : j < 48) :
    ¬(regionSlice (frame root) off len).Contains (savedBase root + BitVec.ofNat 64 j) :=
  fun h => regionSlices_disjoint _ _ _ _ _ c.frameValid bound (by change _ ≤ 1840; decide) _ ⟨h, c.savedMembership j fit⟩

theorem EntryInput.decodedSaved {profile base scope root t} (c : EntryInput profile base scope root)
    (done : DecodeResult base root (decoderChild root) t) : KeepsSaved root t := by
  intro j fit
  have d := decoder_enter base (entered root) ((entered_shape root).1.trans c.live)
    ((entered_shape root).2.1.trans (by rw [c.pc])) c.decoderTarget
  have sp : (entered root).regs.get .rsp - 8#64 = root.regs.get .rsp - 672#64 := by
    rw [(entered_shape root).2.2.1, Regs.get_set_same, BitVec.sub_sub]
    rfl
  change t.mem.read _ = _
  rw [done.frame _ (c.savedOutside (off := 520) (len := 648) (by decide) j fit)
    (.inr (c.savedOutside (off := 1176) (len := 128) (by decide) j fit)), decoderChild, d, sp]
  let w : MemoryEffect := .write .q (root.regs.get .rsp - 672#64) (base + 41#64)
  change (w.apply (entered root).mem).read _ = _
  apply w.frame
  rintro ⟨i, hi, eq⟩
  change i < 8 at hi
  have slice : regionSlice (frame root) 1168 8 = ⟨root.regs.get .rsp - 672#64, 8⟩ :=
    stackRegion_slice (root.regs.get .rsp) 1840 1168 8 (by decide)
  apply c.savedOutside (off := 1168) (len := 8) (by decide) j fit
  rw [slice, eq]
  exact caller_region_contains_offset _ (slice ▸ regionSlice_valid _ _ _ c.frameValid (by change _ ≤ 1840; decide)) i hi

theorem EntryInput.zeroSaved {profile base scope root t} (c : EntryInput profile base scope root)
    (saved : KeepsSaved root t)
    (memory : (zeroExit t).mem = t.mem.writeSize .q (root.regs.get .rcx) 0) :
    KeepsSaved root (zeroExit t) := by
  apply saved.ofFrame
  intro j fit
  rw [memory]
  let w : MemoryEffect := .write .q (root.regs.get .rcx) 0
  change (w.apply t.mem).read _ = _
  apply w.frame
  rintro ⟨i, hi, eq⟩
  apply c.flagApart (savedBase root + BitVec.ofNat 64 j)
  refine ⟨?_, c.frameOffset 1792 48 j (by decide) fit⟩
  rw [eq]
  exact caller_region_contains_offset _ c.flagValid i hi

theorem EntryInput.decodedFlag {profile base scope root t} (c : EntryInput profile base scope root)
    (done : DecodeResult base root (decoderChild root) t) :
    t.mem.readSize .q (root.regs.get .rcx) = root.mem.readSize .q (root.regs.get .rcx) := by
  rw [Crypto.X86_64.byteView_read64, Crypto.X86_64.byteView_read64]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  let p := root.regs.get .rcx + BitVec.ofNat 64 j.val
  have flag : (flagRegion root).Contains p :=
    caller_region_contains_offset _ c.flagValid j.val j.isLt
  have outside : ¬(frame root).Contains p := fun hit => c.flagApart p ⟨flag, hit⟩
  have outsideSlice (off len : Nat) (bound : off + len ≤ 1840) :
      ¬(regionSlice (frame root) off len).Contains p :=
    fun hit => outside (Crypto.HMACSHA256.regionSlice_inside _ _ _ c.frameValid bound _ hit)
  have d := decoder_enter base (entered root) ((entered_shape root).1.trans c.live)
    ((entered_shape root).2.1.trans (by rw [c.pc])) c.decoderTarget
  have sp : (entered root).regs.get .rsp - 8#64 = root.regs.get .rsp - 672#64 := by
    rw [(entered_shape root).2.2.1, Regs.get_set_same, BitVec.sub_sub]
    rfl
  have source : t.mem.read p = root.mem.read p := by
    rw [done.frame p (outsideSlice 520 648 (by decide)) (.inr (outsideSlice 1176 128 (by decide))),
      decoderChild, d, sp]
    let w : MemoryEffect := .write .q (root.regs.get .rsp - 672#64) (base + 41#64)
    change (w.apply (entered root).mem).read p = _
    rw [w.frame]
    · rw [(entered_shape root).2.2.2, ← Crypto.HMACSHA256.X86_64.frame_saved_memory .entry]
      apply Crypto.HMACSHA256.X86_64.frame_saved_outside
      by_contra! fit
      apply outsideSlice 1792 48 (by decide)
      have slice : regionSlice (frame root) 1792 48 = ⟨savedBase root, 48⟩ :=
        stackRegion_slice (root.regs.get .rsp) 1840 1792 48 (by decide)
      have here := caller_region_contains_offset _ (slice ▸ regionSlice_valid _ _ _ c.frameValid
        (by change _ ≤ 1840; decide)) (p - savedBase root).toNat fit
      change (⟨savedBase root, 48⟩ : Region).Contains (savedBase root +
        BitVec.ofNat 64 (p - savedBase root).toNat) at here
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at here
      exact slice.symm ▸ here
    · rintro ⟨i, hi, addr⟩
      change i < 8 at hi
      have slice : regionSlice (frame root) 1168 8 = ⟨root.regs.get .rsp - 672#64, 8⟩ :=
        stackRegion_slice (root.regs.get .rsp) 1840 1168 8 (by decide)
      apply outsideSlice 1168 8 (by decide)
      rw [slice, addr]
      exact caller_region_contains_offset _ (slice ▸ regionSlice_valid _ _ _ c.frameValid
        (by change _ ≤ 1840; decide)) i hi
  simp only [Crypto.X86_64.byteView, Arm64.Memory.ofFn, show t.mem.read (root.regs.get .rcx +
    BitVec.ofNat 64 j.val) = _ from source]
  rfl

#print axioms EntryInput.decodedSaved
#print axioms EntryInput.zeroSaved

end Crypto.Ed25519.Verify.X86_64
