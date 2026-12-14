import Proofs.AES128CTR.ARM64MixCall
import Proofs.AES128CTR.ARM64Literals
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.AES128CTR.ARM64

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset caller_outside_delta)

theorem alignment_mask {p : BitVec 64} (aligned : p.toNat % 16 = 0) : p &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod p.toNat 4).trans aligned

theorem region_word_byte {region : Region} (valid : region.Valid) (i j offset : Nat)
    (inside : offset + 8 * i + j < region.bytes) :
    region.Contains (region.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using caller_region_contains_offset region valid _ inside

def mixScratchRegion (s : Arm64.State) : Region := stackRegion s.sp 64
def mixDataRegion (s : Arm64.State) : Region := ⟨mixBuffer s, 64⟩
def mixKeyRegion (s : Arm64.State) : Region := ⟨mixKeyBuffer s, 64⟩

structure MixRegions (s : Arm64.State) : Prop where
  available : 64 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  dataValid : (mixDataRegion s).Valid
  keyValid : (mixKeyRegion s).Valid
  scratchApartFromData : (mixScratchRegion s).Disjoint (mixDataRegion s)
  keyApartFromData : (mixKeyRegion s).Disjoint (mixDataRegion s)
  keyApartFromScratch : (mixKeyRegion s).Disjoint (mixScratchRegion s)
  scratchRead : ∀ p, (mixScratchRegion s).Contains p → s.mem.canRead p 1 = true
  scratchWrite : ∀ p, (mixScratchRegion s).Contains p → s.mem.canWrite p 1 = true
  dataRead : ∀ p, (mixDataRegion s).Contains p → s.mem.canRead p 1 = true
  dataWrite : ∀ p, (mixDataRegion s).Contains p → s.mem.canWrite p 1 = true
  keyRead : ∀ p, (mixKeyRegion s).Contains p → s.mem.canRead p 1 = true

theorem region_word_fits (r : Region) (words : r.bytes = 64) (i : Fin 8) : 8 * i.val + 8 ≤ r.bytes := by
  have := i.isLt
  omega

private theorem region_plane_byte (r : Region) (valid : r.Valid) (length : r.bytes = 64) (i j : Fin 8) :
    r.Contains (planeAddress r.base i + BitVec.ofNat 64 j.val) := by
  have size := region_word_fits r length i
  have := j.isLt
  simpa only [planeAddress, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using region_word_byte valid i.val j.val 0 (by omega)

private theorem mix_plane_separation_of_regions (s : Arm64.State) (r : MixRegions s) : MixPlaneSeparation (mixBuffer s) (mixStack s) := by
  let scratch := mixScratchRegion s
  let data := mixDataRegion s
  have stackValid : scratch.Valid := stackRegion_valid _ _ r.available
  have scratchSize : scratch.bytes = 64 := rfl
  have dataSize : data.bytes = 64 := rfl
  constructor
  · intro i j k
    have valid := regionSlice_valid scratch (8 * j.val) 8 stackValid (region_word_fits scratch scratchSize j)
    apply caller_outside_delta _ valid
    intro overlap
    exact r.scratchApartFromData _ ⟨regionSlice_inside scratch _ _ stackValid (region_word_fits scratch scratchSize j) _ overlap,
      region_plane_byte data r.dataValid dataSize i k⟩
  · intro i j k
    have valid := regionSlice_valid data (8 * j.val) 8 r.dataValid (region_word_fits data dataSize j)
    apply caller_outside_delta _ valid
    intro overlap
    exact r.scratchApartFromData _ ⟨region_plane_byte scratch stackValid scratchSize i k,
      regionSlice_inside data _ _ r.dataValid (region_word_fits data dataSize j) _ overlap⟩

theorem mix_access_of_regions (base : BitVec 64) (s : Arm64.State) (r : MixRegions s)
    (loaded : CtrLiteralsLoaded base s.mem) (pc : s.pc = CtrRoutine.mix.address base + 4#64) : MixAccess s := by
  let scratch := mixScratchRegion s
  let data := mixDataRegion s
  let key := mixKeyRegion s
  have reserved : (Crypto.Poly1305.ARM64.reserveLocals s 64#12).pc = CtrRoutine.mix.address base + 8#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have mask := loaded_row_masks base (Crypto.Poly1305.ARM64.reserveLocals s 64#12) loaded reserved
  have stackValid : scratch.Valid := stackRegion_valid _ _ r.available
  refine ⟨mask, alignment_mask (stackRegion_aligned _ _ r.aligned (by decide) r.available), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact caller_region_read s.mem data r.dataValid r.dataRead (8 * i.val) 8 (region_word_fits data rfl i)
  · intro i
    exact caller_region_write s.mem data r.dataValid r.dataWrite (8 * i.val) 8 (region_word_fits data rfl i)
  · intro _ i
    exact caller_region_read s.mem scratch stackValid r.scratchRead (8 * i.val) 8 (region_word_fits scratch rfl i)
  · intro _ i
    exact caller_region_write s.mem scratch stackValid r.scratchWrite (8 * i.val) 8 (region_word_fits scratch rfl i)
  · intro _
    exact mix_plane_separation_of_regions s r
  · intro i
    exact caller_region_read s.mem key r.keyValid r.keyRead (8 * i.val) 8 (region_word_fits key rfl i)
  · intro i j
    exact caller_outside_delta data r.dataValid _ (fun overlap => r.keyApartFromData _ ⟨region_plane_byte key r.keyValid rfl i j, overlap⟩)
  · intro _ i j
    exact caller_outside_delta scratch stackValid _ (fun overlap => r.keyApartFromScratch _ ⟨region_plane_byte key r.keyValid rfl i j, overlap⟩)

theorem mix_call_access_of_regions (base : BitVec 64) (s : Arm64.State) (r : MixRegions s)
    (loaded : CtrLiteralsLoaded base s.mem) (pc : s.pc = CtrRoutine.mix.address base)
    (selectorRead : s.mem.canRead (s.readReg64 .x2) 8 = true) : MixCallAccess s :=
  by
  have data : mixDataRegion (mixSelected s) = mixDataRegion s := by rfl
  have key : mixKeyRegion (mixSelected s) = mixKeyRegion s := by rfl
  have scratch : mixScratchRegion (mixSelected s) = mixScratchRegion s := rfl
  have selected : MixRegions (mixSelected s) := by
    refine ⟨r.available, r.aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [data, key, scratch]
    exacts [r.dataValid, r.keyValid, r.scratchApartFromData, r.keyApartFromData,
      r.keyApartFromScratch, r.scratchRead, r.scratchWrite, r.dataRead, r.dataWrite, r.keyRead]
  exact ⟨selectorRead, mix_access_of_regions base (mixSelected s) selected loaded (congrArg (· + 4#64) pc)⟩

end Crypto.AES128CTR.ARM64
