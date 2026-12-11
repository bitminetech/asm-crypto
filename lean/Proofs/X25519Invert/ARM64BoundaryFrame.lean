import Proofs.X25519Invert.ARM64SavedFrame

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.AES128CTR.ARM64 (savedFrame)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)

private theorem outsideStackSlice (s : Arm64.State) (r : EntryRegions s) {p : BitVec 64}
    (outside : ¬(stackRegionOf s).Contains p) (off bytes : Nat) (fits : off + bytes ≤ 224) :
    bytes ≤ (p - (regionSlice (stackRegionOf s) off bytes).base).toNat := by
  let stack := stackRegionOf s
  have valid : stack.Valid := stackRegion_valid s.sp 224 r.available
  have bound : off + bytes ≤ stack.bytes := fits
  exact caller_outside_delta _ (regionSlice_valid stack off bytes valid bound) p
    (fun h => outside (regionSlice_inside stack off bytes valid bound p h))

private theorem outsideWriters (s : Arm64.State) (r : EntryRegions s) {p : BitVec 64}
    (outside : ¬(stackRegionOf s).Contains p) :
    let loc := savedFrame s - 64#64
    96 ≤ (p - savedFrame s).toNat ∧ OutsideBody loc p := by
  dsimp only
  have saved : (regionSlice (stackRegionOf s) 128 96).base = savedFrame s :=
    congrArg Region.base (stackRegion_slice s.sp 224 128 96 (by decide))
  have localSP : (regionSlice (stackRegionOf s) 64 32).base = savedFrame s - 64#64 := by
    rw [show regionSlice (stackRegionOf s) 64 32 = _ from stackRegion_slice s.sp 224 64 32 (by decide)]
    unfold savedFrame
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have accum : (regionSlice (stackRegionOf s) 96 32).base = savedFrame s - 64#64 + 32#64 := by
    rw [show regionSlice (stackRegionOf s) 96 32 = _ from stackRegion_slice s.sp 224 96 32 (by decide)]
    unfold savedFrame
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have scratch : (regionSlice (stackRegionOf s) 0 64).base = savedFrame s - 64#64 - 64#64 := by
    rw [show regionSlice (stackRegionOf s) 0 64 = _ from stackRegion_slice s.sp 224 0 64 (by decide)]
    unfold savedFrame
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [saved] using outsideStackSlice s r outside 128 96 (by decide)
  · simpa only [scratch] using outsideStackSlice s r outside 0 64 (by decide)
  · simpa only [localSP] using outsideStackSlice s r outside 64 32 (by decide)
  · simpa only [accum] using outsideStackSlice s r outside 96 32 (by decide)

theorem entry_outside (s : Arm64.State) (r : EntryRegions s) {p : BitVec 64}
    (outside : ¬(stackRegionOf s).Contains p) : (runDecoded entry s).mem.cells p = s.mem.cells p := by
  obtain ⟨sp, mem, _⟩ := entry_effect s (initial_save s r) (initial_initialize s r)
  obtain ⟨saved, _, _, accumulator⟩ := outsideWriters s r outside
  rw [mem, storeWords_eq, writeWords_outside _ _ _ _ _ (sp.symm ▸ accumulator), frameMem]
  exact writeWords_outside _ _ _ _ _ saved

theorem body_outside (s out : Arm64.State) (r : EntryRegions s)
    (body : BodyFrame (runDecoded entry s) out) {p : BitVec 64}
    (outside : ¬(stackRegionOf s).Contains p) : out.mem.cells p = s.mem.cells p := by
  have sp := (entry_effect s (initial_save s r) (initial_initialize s r)).1
  exact (body.outside p (sp.symm ▸ (outsideWriters s r outside).2)).trans (entry_outside s r outside)

theorem entry_input_apart (s : Arm64.State) (r : EntryRegions s) : InputApart (runDecoded entry s) := by
  obtain ⟨sp, _, _, _, _, _, source⟩ := entry_effect s (initial_save s r) (initial_initialize s r)
  unfold InputApart
  rw [sp, source]
  intro n hn
  have inside := caller_region_contains_offset _ r.sourceValid _ hn
  have outside : ¬(stackRegionOf s).Contains (s.readReg64 .x0 + BitVec.ofNat 64 n) :=
    fun h => r.sourceApart _ ⟨h, inside⟩
  exact (outsideWriters s r outside).2

end Crypto.X25519.Invert.ARM64
