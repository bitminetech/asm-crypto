import Proofs.AES128CTR.ARM64EncryptReplay
import Proofs.AES128CTR.ARM64Literals
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.AES128CTR.ARM64

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset disjoint_subsets
  stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned)
open Crypto.ARM64.Imported (runDecoded caller_region_read caller_region_write caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem writeWords_canRead writeWords_canWrite)

def encryptStackRegion (s : Arm64.State) : Region := stackRegion s.sp 384
def encryptDataRegion (s : Arm64.State) : Region := ⟨encrypt4Input s, 64⟩
def encryptScheduleRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 704⟩

structure Encrypt4Regions (s : Arm64.State) : Prop where
  available : 384 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  dataValid : (encryptDataRegion s).Valid
  scheduleValid : (encryptScheduleRegion s).Valid
  dataApartFromStack : (encryptStackRegion s).Disjoint (encryptDataRegion s)
  scheduleApartFromStack : (encryptStackRegion s).Disjoint (encryptScheduleRegion s)
  scheduleApartFromData : (encryptDataRegion s).Disjoint (encryptScheduleRegion s)
  stackRead : ∀ p, (encryptStackRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (encryptStackRegion s).Contains p → s.mem.canWrite p 1 = true
  dataRead : ∀ p, (encryptDataRegion s).Contains p → s.mem.canRead p 1 = true
  dataWrite : ∀ p, (encryptDataRegion s).Contains p → s.mem.canWrite p 1 = true
  scheduleRead : ∀ p, (encryptScheduleRegion s).Contains p → s.mem.canRead p 1 = true

private def encryptSaveRegion (s : Arm64.State) : Region := stackRegion s.sp 96

theorem alignment_mask {p : BitVec 64} (aligned : p.toNat % 16 = 0) : p &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod p.toNat 4).trans aligned

private theorem encrypt_save_inside (s : Arm64.State) (r : Encrypt4Regions s) (p : BitVec 64)
    (inside : (encryptSaveRegion s).Contains p) : (encryptStackRegion s).Contains p := by
  have slice : regionSlice (encryptStackRegion s) 288 96 = encryptSaveRegion s := stackRegion_slice _ 384 288 96 (by decide)
  exact regionSlice_inside _ 288 96 (stackRegion_valid _ _ r.available) (by change 288 + 96 ≤ 384; decide) p (slice ▸ inside)

theorem encrypt_frame_access_of_regions (s : Arm64.State) (r : Encrypt4Regions s) : EncryptFrameAccess s := by
  have room : 96 ≤ s.sp.toNat := by have := r.available; omega
  have valid : (encryptSaveRegion s).Valid := stackRegion_valid _ _ room
  have baseAligned : (encrypt4Frame s).toNat % 16 = 0 := stackRegion_aligned _ _ r.aligned (by decide) room
  have read (p : BitVec 64) (inside : (encryptSaveRegion s).Contains p) := r.stackRead p (encrypt_save_inside s r p inside)
  have write (p : BitVec 64) (inside : (encryptSaveRegion s).Contains p) := r.stackWrite p (encrypt_save_inside s r p inside)
  refine ⟨?_, alignment_mask baseAligned, ?_, ?_, ?_, ?_, ?_⟩
  · change (s.sp &&& 15#64 == 0#64) = true
    exact beq_iff_eq.mpr (alignment_mask r.aligned)
  · intro i
    exact caller_region_read s.mem _ valid read (8 * i.val) 8 (by have := i.isLt; change _ ≤ 96; omega)
  · intro i
    exact caller_region_write s.mem _ valid write (8 * i.val) 8 (by have := i.isLt; change _ ≤ 96; omega)
  · intro i j
    apply caller_outside_delta _ valid
    intro saved
    have bounds : 8 * i.val + j.val < (encryptDataRegion s).bytes := by have := i.isLt; have := j.isLt; change _ < 64; omega
    have data := caller_region_contains_offset _ r.dataValid _ bounds
    apply r.dataApartFromStack _ ⟨encrypt_save_inside s r _ saved, ?_⟩
    simpa only [encryptDataRegion, planeAddress, BitVec.ofNat_add, BitVec.add_assoc] using data
  · intro round i j
    apply caller_outside_delta _ valid
    intro saved
    have bounds : 64 * round.val + 8 * i.val + j.val < (encryptScheduleRegion s).bytes := by
      have := round.isLt
      have := i.isLt
      have := j.isLt
      change _ < 704
      omega
    have key := caller_region_contains_offset _ r.scheduleValid _ bounds
    apply r.scheduleApartFromStack _ ⟨encrypt_save_inside s r _ saved, ?_⟩
    simpa only [encryptScheduleRegion, planeAddress, BitVec.ofNat_add, BitVec.add_assoc] using key
  · intro i j
    apply caller_outside_delta _ r.dataValid
    intro data
    have bounds : 8 * i.val + j.val < (encryptSaveRegion s).bytes := by have := i.isLt; have := j.isLt; change _ < 96; omega
    have slot := caller_region_contains_offset _ valid _ bounds
    apply r.dataApartFromStack _ ⟨encrypt_save_inside s r _ ?_, data⟩
    simpa only [encryptSaveRegion, stackRegion, encrypt4Frame, BitVec.ofNat_add, BitVec.add_assoc] using slot

def sboxStackRegion (s : Arm64.State) : Region := stackRegion s.sp 288
def sboxDataRegion (s : Arm64.State) : Region := ⟨sboxBuffer s, 64⟩

structure SboxRegions (s : Arm64.State) : Prop where
  available : 288 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  dataValid : (sboxDataRegion s).Valid
  apart : (sboxStackRegion s).Disjoint (sboxDataRegion s)
  stackRead : ∀ p, (sboxStackRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (sboxStackRegion s).Contains p → s.mem.canWrite p 1 = true
  dataRead : ∀ p, (sboxDataRegion s).Contains p → s.mem.canRead p 1 = true
  dataWrite : ∀ p, (sboxDataRegion s).Contains p → s.mem.canWrite p 1 = true

private theorem region_word_byte {region : Region} (valid : region.Valid) (i j offset : Nat)
    (inside : offset + 8 * i + j < region.bytes) :
    region.Contains (region.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using caller_region_contains_offset region valid _ inside

theorem sbox_access_of_regions (s : Arm64.State) (r : SboxRegions s) : SboxAccess s := by
  let stack := sboxStackRegion s
  let data := sboxDataRegion s
  let saved := regionSlice stack 256 32
  have valid : stack.Valid := stackRegion_valid _ _ r.available
  have fits : 256 + 32 ≤ stack.bytes := by change 256 + 32 ≤ 288; decide
  have savedValid : saved.Valid := regionSlice_valid stack 256 32 valid fits
  have readStack (offset size : Nat) (bound : offset + size ≤ 288) := caller_region_read s.mem stack valid r.stackRead offset size bound
  have writeStack (offset size : Nat) (bound : offset + size ≤ 288) := caller_region_write s.mem stack valid r.stackWrite offset size bound
  refine ⟨alignment_mask (stackRegion_aligned _ _ r.aligned (by decide) r.available), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact caller_region_read s.mem data r.dataValid r.dataRead (8 * i.val) 8 (by have := i.isLt; change _ ≤ 64; omega)
  · intro i
    exact caller_region_write s.mem data r.dataValid r.dataWrite (8 * i.val) 8 (by have := i.isLt; change _ ≤ 64; omega)
  · intro slot i
    have bound : 64 * slot.val + 8 * i.val + 8 ≤ 288 := by have := slot.isLt; have := i.isLt; omega
    simpa only [stack, sboxStackRegion, stackRegion, sboxSlot, sboxStack, BitVec.ofNat_add, BitVec.add_assoc] using
      readStack (64 * slot.val + 8 * i.val) 8 bound
  · intro slot i
    have bound : 64 * slot.val + 8 * i.val + 8 ≤ 288 := by have := slot.isLt; have := i.isLt; omega
    simpa only [stack, sboxStackRegion, stackRegion, sboxSlot, sboxStack, BitVec.ofNat_add, BitVec.add_assoc] using
      writeStack (64 * slot.val + 8 * i.val) 8 bound
  · intro i
    have bound : 256 + 8 * i.val + 8 ≤ 288 := by have := i.isLt; omega
    simpa only [stack, sboxStackRegion, stackRegion, sboxSavedBase, sboxStack, BitVec.ofNat_add, BitVec.add_assoc] using
      readStack (256 + 8 * i.val) 8 bound
  · intro i
    have bound : 256 + 8 * i.val + 8 ≤ 288 := by have := i.isLt; omega
    simpa only [stack, sboxStackRegion, stackRegion, sboxSavedBase, sboxStack, BitVec.ofNat_add, BitVec.add_assoc] using
      writeStack (256 + 8 * i.val) 8 bound
  · intro i j
    apply caller_outside_delta _ savedValid
    intro slot
    have bytes : 0 + 8 * i.val + j.val < data.bytes := by have := i.isLt; have := j.isLt; change _ < 64; omega
    apply r.apart _ ⟨regionSlice_inside stack 256 32 valid fits _ slot, ?_⟩
    simpa only [data, sboxDataRegion, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using region_word_byte r.dataValid i.val j.val 0 bytes
  · intro i j
    apply caller_outside_delta _ r.dataValid
    intro payload
    have bytes : 0 + 8 * i.val + j.val < saved.bytes := by have := i.isLt; have := j.isLt; change _ < 32; omega
    have inSave := region_word_byte savedValid i.val j.val 0 bytes
    apply r.apart _ ⟨regionSlice_inside stack 256 32 valid fits _ ?_, payload⟩
    simpa only [saved, stack, sboxStackRegion, stackRegion, regionSlice, sboxSavedBase, sboxStack, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using inSave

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

private theorem region_word_fits (r : Region) (words : r.bytes = 64) (i : Fin 8) : 8 * i.val + 8 ≤ r.bytes := by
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
    (loaded : CtrLiteralsLoaded base s.mem) (pc : s.pc = CtrRoutine.mix.address base) : MixAccess s := by
  let scratch := mixScratchRegion s
  let data := mixDataRegion s
  let key := mixKeyRegion s
  have reserved : (Crypto.Poly1305.ARM64.reserveLocals s 64#12).pc = CtrRoutine.mix.address base + 4#64 :=
    congrArg (· + 4#64) pc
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

def encryptBodyStackRegion (s : Arm64.State) : Region := stackRegion s.sp 288
def encryptBodyDataRegion (s : Arm64.State) : Region := ⟨blocksRegister s, 64⟩
def encryptBodyKeyRegion (s : Arm64.State) : Region := ⟨scheduleRegister s, 704⟩

structure EncryptBodyRegions (s : Arm64.State) : Prop where
  available : 288 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  dataValid : (encryptBodyDataRegion s).Valid
  keysValid : (encryptBodyKeyRegion s).Valid
  dataApartFromStack : (encryptBodyStackRegion s).Disjoint (encryptBodyDataRegion s)
  keysApartFromStack : (encryptBodyStackRegion s).Disjoint (encryptBodyKeyRegion s)
  keysApartFromData : (encryptBodyDataRegion s).Disjoint (encryptBodyKeyRegion s)
  stackRead : ∀ p, (encryptBodyStackRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (encryptBodyStackRegion s).Contains p → s.mem.canWrite p 1 = true
  dataRead : ∀ p, (encryptBodyDataRegion s).Contains p → s.mem.canRead p 1 = true
  dataWrite : ∀ p, (encryptBodyDataRegion s).Contains p → s.mem.canWrite p 1 = true
  keysRead : ∀ p, (encryptBodyKeyRegion s).Contains p → s.mem.canRead p 1 = true

private theorem encrypt_body_region_advance {s out : Arm64.State} (r : EncryptBodyRegions s)
    (stack : out.sp = s.sp) (data : blocksRegister out = blocksRegister s) (keys : scheduleRegister out = scheduleRegister s)
    (preservesRead : ∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true)
    (preservesWrite : ∀ p n, s.mem.canWrite p n = true → out.mem.canWrite p n = true) : EncryptBodyRegions out := by
  have stackRegionEq : encryptBodyStackRegion out = encryptBodyStackRegion s := congrArg (fun top => stackRegion top 288) stack
  have dataRegionEq : encryptBodyDataRegion out = encryptBodyDataRegion s := congrArg (fun p => ⟨p, 64⟩ : _ → Region) data
  have keysRegionEq : encryptBodyKeyRegion out = encryptBodyKeyRegion s := congrArg (fun p => ⟨p, 704⟩ : _ → Region) keys
  refine ⟨stack ▸ r.available, stack ▸ r.aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dataRegionEq]; exact r.dataValid
  · rw [keysRegionEq]; exact r.keysValid
  · rw [stackRegionEq, dataRegionEq]; exact r.dataApartFromStack
  · rw [stackRegionEq, keysRegionEq]; exact r.keysApartFromStack
  · rw [dataRegionEq, keysRegionEq]; exact r.keysApartFromData
  · rw [stackRegionEq]; exact fun p h => preservesRead p 1 (r.stackRead p h)
  · rw [stackRegionEq]; exact fun p h => preservesWrite p 1 (r.stackWrite p h)
  · rw [dataRegionEq]; exact fun p h => preservesRead p 1 (r.dataRead p h)
  · rw [dataRegionEq]; exact fun p h => preservesWrite p 1 (r.dataWrite p h)
  · rw [keysRegionEq]; exact fun p h => preservesRead p 1 (r.keysRead p h)

private theorem encrypt_schedule_outside_of_regions (s : Arm64.State) (r : EncryptBodyRegions s) : EncryptScheduleOutside s := by
  intro k i j
  let p := planeAddress (scheduleAt s k) i + BitVec.ofNat 64 j.val
  let stack := encryptBodyStackRegion s
  have valid : stack.Valid := stackRegion_valid _ _ r.available
  have options : 64 * k.val + 8 * i.val + j.val < (encryptBodyKeyRegion s).bytes := by
    have := k.isLt
    have := i.isLt
    have := j.isLt
    change _ < 704
    omega
  have inKey : (encryptBodyKeyRegion s).Contains p := region_word_byte r.keysValid i.val j.val (64 * k.val) options
  have offStack : ¬stack.Contains p := fun member => r.keysApartFromStack p ⟨member, inKey⟩
  have offData : ¬(encryptBodyDataRegion s).Contains p := fun member => r.keysApartFromData p ⟨member, inKey⟩
  have span (offset size : Nat) (within : offset + size ≤ stack.bytes) :
      size ≤ (p - (stack.base + BitVec.ofNat 64 offset)).toNat :=
    caller_outside_delta (regionSlice stack offset size) (regionSlice_valid stack offset size valid within) p
      (fun member => offStack (regionSlice_inside stack offset size valid within p member))
  refine ⟨caller_outside_delta _ r.dataValid p offData, ?_, ?_, ?_⟩
  · intro slot
    exact span (64 * slot.val) 64 (by have := slot.isLt; change _ ≤ 288; omega)
  · exact span 256 32 (by change _ ≤ 288; decide)
  · have slice : regionSlice stack 224 64 = stackRegion s.sp 64 := stackRegion_slice _ 288 224 64 (by decide)
    have distance := span 224 64 (by change _ ≤ 288; decide)
    change 64 ≤ (p - (regionSlice stack 224 64).base).toNat at distance
    rw [slice] at distance
    exact distance

private theorem encrypt_sbox_regions (s : Arm64.State) (r : EncryptBodyRegions s) : SboxRegions (encryptRoundSboxEntry s) := by
  obtain ⟨data, _, _, _, memory, sp, _, _, _⟩ := encrypt_sbox_call_effect s
  have stack : sboxStackRegion (encryptRoundSboxEntry s) = encryptBodyStackRegion s := by unfold sboxStackRegion encryptBodyStackRegion; rw [sp]
  have payload : sboxDataRegion (encryptRoundSboxEntry s) = encryptBodyDataRegion s := by unfold sboxDataRegion encryptBodyDataRegion; rw [data]
  refine ⟨sp ▸ r.available, sp ▸ r.aligned, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [payload]; exact r.dataValid
  · rw [stack, payload]; exact r.dataApartFromStack
  · rw [stack, memory]; exact r.stackRead
  · rw [stack, memory]; exact r.stackWrite
  · rw [payload, memory]; exact r.dataRead
  · rw [payload, memory]; exact r.dataWrite

set_option maxRecDepth 8192 in
theorem encrypt_round_access_of_regions (base : BitVec 64) (s : Arm64.State) (round : Fin 10)
    (index : roundRegister s = BitVec.ofNat 64 (round.val + 1)) (r : EncryptBodyRegions s)
    (pc : s.pc = CtrRoutine.encrypt.address base + 0x54#64) (live : s.status = .Running)
    (code : CtrCodeLoaded base s.mem) (literal : CtrLiteralsLoaded base s.mem) : EncryptRoundAccess s round := by
  let entry := encryptRoundSboxEntry s
  let mixed := encryptRoundMixEntry s
  have sub := sbox_access_of_regions entry (encrypt_sbox_regions s r)
  obtain ⟨setup, arrived, ready⟩ := encrypt_sbox_entry_observed base s pc live code
  have substitute := sbox_native_observed base entry sub arrived ready (setup.keeps_code code)
  have front := setup.append substitute
  obtain ⟨data, key, _, _, _, _, memory, sp, _, _, cursor⟩ := encrypt_mix_call_from_sbox s round index sub
  have loadedMix : CtrLiteralsLoaded base mixed.mem := by rw [memory]; exact front.keeps_literals literal
  have atMix : mixed.pc = CtrRoutine.mix.address base := by rw [cursor, pc, CtrRoutine.address, CtrRoutine.address, BitVec.add_assoc, BitVec.add_assoc]; rfl
  let body := encryptBodyStackRegion s
  let keyTable := encryptBodyKeyRegion s
  have bodyValid : body.Valid := stackRegion_valid _ _ r.available
  have scratch : mixScratchRegion mixed = regionSlice body 224 64 := by
    rw [show regionSlice body 224 64 = stackRegion s.sp 64 from stackRegion_slice _ 288 224 64 (by decide)]
    unfold mixScratchRegion
    rw [sp]
  have payload : mixDataRegion mixed = encryptBodyDataRegion s := by unfold mixDataRegion encryptBodyDataRegion; rw [data]
  have keySlice : mixKeyRegion mixed = regionSlice keyTable (64 * (round.val + 1)) 64 := by
    unfold mixKeyRegion regionSlice keyTable encryptBodyKeyRegion
    rw [key, encryptRoundKey]
  have keyFits : 64 * (round.val + 1) + 64 ≤ keyTable.bytes := by have := round.isLt; change _ ≤ 704; omega
  have stackFits : 224 + 64 ≤ body.bytes := by change _ ≤ 288; decide
  have insideStack (p : BitVec 64) (h : (mixScratchRegion mixed).Contains p) : body.Contains p := by
    rw [scratch] at h
    exact regionSlice_inside body 224 64 bodyValid stackFits p h
  have insideKeys (p : BitVec 64) (h : (mixKeyRegion mixed).Contains p) : keyTable.Contains p := by
    rw [keySlice] at h
    exact regionSlice_inside keyTable _ _ r.keysValid keyFits p h
  have mixRegions : MixRegions mixed := by
    refine ⟨by rw [sp]; have := r.available; omega, sp ▸ r.aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [payload]; exact r.dataValid
    · rw [keySlice]; exact regionSlice_valid _ _ _ r.keysValid keyFits
    · rw [payload]
      exact fun p h => r.dataApartFromStack p ⟨insideStack p h.1, h.2⟩
    · rw [payload]
      exact fun p h => r.keysApartFromData p ⟨h.2, insideKeys p h.1⟩
    · exact fun p h => r.keysApartFromStack p ⟨insideStack p h.2, insideKeys p h.1⟩
    · rw [memory]; exact fun p h => front.keeps_read p 1 (r.stackRead p (insideStack p h))
    · rw [memory]; exact fun p h => (front.keeps_write p 1).trans (r.stackWrite p (insideStack p h))
    · rw [payload, memory]; exact fun p h => front.keeps_read p 1 (r.dataRead p h)
    · rw [payload, memory]; exact fun p h => (front.keeps_write p 1).trans (r.dataWrite p h)
    · rw [memory]; exact fun p h => front.keeps_read p 1 (r.keysRead p (insideKeys p h))
  refine ⟨sub, mix_access_of_regions base mixed mixRegions loadedMix atMix, ?_⟩
  intro i j
  have shared := encrypt_schedule_outside_of_regions s r ⟨round.val + 1, by have := round.isLt; omega⟩ i j
  have stack := (encrypt_sbox_call_effect s).2.2.2.2.2.1
  have identity : sboxStack entry = sboxStack s := by unfold sboxStack; rw [stack]
  dsimp only
  rw [identity]
  exact ⟨shared.substitution, shared.saved, shared.data⟩

set_option maxRecDepth 8192 in
private theorem encrypt_initial_access_of_regions (base : BitVec 64) (s : Arm64.State) (r : EncryptBodyRegions s)
    (pc : s.pc = CtrRoutine.encrypt.address base + 0x24#64) (literals : CtrLiteralsLoaded base s.mem) : EncryptInitialAccess s := by
  let entered := encryptBitsliceEntry s 0#16 0x84#64
  obtain ⟨buf, direction, _, _, mem, _, _, _, address⟩ := encrypt_bitslice_entry s 0#16 0x84#64
  have arrived : entered.pc = CtrRoutine.bitslice.address base := by
    rw [address, pc, CtrRoutine.address, CtrRoutine.address, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have data (i : Fin 8) : s.mem.canRead (planeAddress (blocksRegister s) i) 8 = true :=
    caller_region_read s.mem _ r.dataValid r.dataRead (8 * i.val) 8 (region_word_fits (encryptBodyDataRegion s) rfl i)
  have source : CtrLiteralsLoaded base entered.mem := mem ▸ literals
  have placed : entered.readReg64 .x1 = directionLiteralAddress base false := by
    rw [direction, pc]
    simp only [CtrRoutine.address, directionLiteralAddress, literalAddress, BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  have access := loaded_bitslice_direction base entered.mem source false
  rw [← placed] at access
  refine ⟨⟨loaded_bitslice_reads base entered source arrived ?_ access.1, access.2⟩, data, ?_, ?_, ?_⟩
  · intro i
    rw [mem, buf]
    exact data i
  · intro i
    exact caller_region_write s.mem _ r.dataValid r.dataWrite (8 * i.val) 8 (region_word_fits (encryptBodyDataRegion s) rfl i)
  · intro i
    exact caller_region_read s.mem _ r.keysValid r.keysRead (8 * i.val) 8 (by have := i.isLt; change _ ≤ 704; omega)
  · intro k i j
    exact (encrypt_schedule_outside_of_regions s r k i j).data

private structure EncryptRoundsRegions (base : BitVec 64) (s : Arm64.State) (n : Nat) : Prop where
  access : ∀ r : Fin 10, r.val < n → EncryptRoundAccess (encryptRounds s r.val) r
  current : EncryptBodyRegions (encryptRounds s n)
  index : roundRegister (encryptRounds s n) = BitVec.ofNat 64 (n + 1)
  cursor : (encryptRounds s n).pc = CtrRoutine.encrypt.address base + (if n = 10 then 0x7c#64 else 0x54#64)
  live : (encryptRounds s n).status = .Running
  code : CtrCodeLoaded base (encryptRounds s n).mem
  literals : CtrLiteralsLoaded base (encryptRounds s n).mem

set_option maxRecDepth 8192 in
private theorem encrypt_rounds_regions (base : BitVec 64) (s : Arm64.State) (n : Nat) (limit : n ≤ 10)
    (r : EncryptBodyRegions s) (index : roundRegister s = 1#64) (pc : s.pc = CtrRoutine.encrypt.address base + 0x54#64)
    (live : s.status = .Running) (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem) :
    EncryptRoundsRegions base s n := by
  induction n with
  | zero => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, r, index, pc, live, code, literals⟩
  | succ n ih =>
    let j : Fin 10 := ⟨n, by omega⟩
    let current := encryptRounds s n
    have before := ih (by omega)
    have atLoop : current.pc = CtrRoutine.encrypt.address base + 0x54#64 := by
      rw [before.cursor, if_neg (by omega : n ≠ 10)]
    have grants := encrypt_round_access_of_regions base current j before.index before.current atLoop before.live before.code before.literals
    have path := encrypt_round_observed base current j before.index grants atLoop before.live before.code
    obtain ⟨_, keys, data, count, sp, status, addr, frame⟩ := encrypt_round_effect current j before.index grants
    have location : (encryptRounds s (n + 1)).pc = CtrRoutine.encrypt.address base + (if n + 1 = 10 then 0x7c#64 else 0x54#64) := by
      change (executeEncryptRound current).pc = _
      rw [addr, atLoop]
      by_cases last : n = 9
      · simp only [show j.val = n from rfl, last, BitVec.add_assoc]
        rfl
      · rw [if_neg (show j.val ≠ 9 from last), if_neg (by omega : n + 1 ≠ 10)]
    refine ⟨?_, encrypt_body_region_advance before.current sp data keys frame.readable frame.writable, count, location,
      status.trans before.live, path.keeps_code before.code, path.keeps_literals before.literals⟩
    intro q used
    by_cases earlier : q.val < n
    · exact before.access q earlier
    · have equal : q = j := Fin.ext (by change q.val = n; omega)
      subst q
      exact grants

set_option maxRecDepth 8192 in
private theorem encrypt_final_reads_of_regions (base : BitVec 64) (s : Arm64.State) (r : EncryptBodyRegions s)
    (pc : s.pc = CtrRoutine.encrypt.address base + 0x7c#64) (literals : CtrLiteralsLoaded base s.mem) :
    FixedBitsliceReads (encryptBitsliceEntry s 1#16 0x2c#64) 1#64 := by
  let inverse := encryptBitsliceEntry s 1#16 0x2c#64
  obtain ⟨buffer, direction, _, _, memory, _, _, _, address⟩ := encrypt_bitslice_entry s 1#16 0x2c#64
  have returned : inverse.pc = CtrRoutine.bitslice.address base := by
    rw [address, pc, CtrRoutine.address, CtrRoutine.address, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have source : CtrLiteralsLoaded base inverse.mem := by rw [memory]; exact literals
  have placed : inverse.readReg64 .x1 = directionLiteralAddress base true := by
    rw [direction, pc]
    simp only [CtrRoutine.address, directionLiteralAddress, literalAddress, BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  have access := loaded_bitslice_direction base inverse.mem source true
  rw [← placed] at access
  refine ⟨loaded_bitslice_reads base inverse source returned ?_ access.1, access.2⟩
  intro i
  rw [memory, buffer]
  exact caller_region_read _ _ r.dataValid r.dataRead (8 * i.val) 8 (region_word_fits (encryptBodyDataRegion s) rfl i)

attribute [local irreducible] encryptRounds prepareEncryptRounds

set_option maxRecDepth 8192 in
theorem encrypt_body_access_of_regions (base : BitVec 64) (s : Arm64.State) (r : EncryptBodyRegions s)
    (pc : s.pc = CtrRoutine.encrypt.address base + 0x24#64) (live : s.status = .Running)
    (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem) : EncryptBodyAccess s := by
  let ready := prepareEncryptRounds s
  let out := encryptRounds ready 10
  have initial := encrypt_initial_access_of_regions base s r pc literals
  have prep := prepare_encrypt_rounds_observed base s initial pc live code
  obtain ⟨_, _, keys, data, index, stack, _, cursor, _, read, write⟩ := prepare_encrypt_rounds s initial
  have atRound : ready.pc = CtrRoutine.encrypt.address base + 0x54#64 := by rw [cursor, pc, BitVec.add_assoc]; rfl
  have prepared := encrypt_body_region_advance r stack data keys read write
  have last := encrypt_rounds_regions base ready 10 (by decide) prepared index atRound prep.done_running
    (prep.keeps_code code) (prep.keeps_literals literals)
  have returned : out.pc = CtrRoutine.encrypt.address base + 0x7c#64 := last.cursor
  exact ⟨initial, fun r => last.access r r.isLt, encrypt_schedule_outside_of_regions s r,
    encrypt_final_reads_of_regions base out last.current returned last.literals⟩

private theorem encrypt_body_regions (s : Arm64.State) (r : Encrypt4Regions s) : EncryptBodyRegions (encrypt4BodyEntry s) := by
  let out := encrypt4BodyEntry s
  let stack := encryptStackRegion s
  have save := encrypt_frame_access_of_regions s r
  obtain ⟨mem, sp, _, key, data, _⟩ := encrypt4_entry_effect s save
  have avail : 96 ≤ s.sp.toNat := by have := r.available; omega
  have top : (encrypt4Frame s).toNat + 96 = s.sp.toNat := Crypto.HMACSHA256.frame_base_end _ _ avail
  have aligned : (encrypt4Frame s).toNat % 16 = 0 := stackRegion_aligned _ _ r.aligned (by decide) avail
  have frame : encryptBodyStackRegion out = regionSlice stack 0 288 := by
    unfold encryptBodyStackRegion stack encryptStackRegion stackRegion regionSlice
    rw [sp, encrypt4Frame, BitVec.sub_sub, BitVec.add_zero]
    rfl
  have payload : encryptBodyDataRegion out = encryptDataRegion s := by unfold encryptBodyDataRegion encryptDataRegion; rw [data]
  have keys : encryptBodyKeyRegion out = encryptScheduleRegion s := by unfold encryptBodyKeyRegion encryptScheduleRegion; rw [key]
  have inside (p : BitVec 64) (h : (encryptBodyStackRegion out).Contains p) : stack.Contains p := by
    rw [frame] at h
    exact regionSlice_inside stack 0 288 (stackRegion_valid _ _ r.available) (by change 288 ≤ 384; decide) p h
  refine ⟨by rw [sp]; have := r.available; omega, sp ▸ aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [payload]; exact r.dataValid
  · rw [keys]; exact r.scheduleValid
  · rw [payload]; exact fun p h => r.dataApartFromStack p ⟨inside p h.1, h.2⟩
  · rw [keys]; exact fun p h => r.scheduleApartFromStack p ⟨inside p h.1, h.2⟩
  · rw [payload, keys]; exact r.scheduleApartFromData
  · intro p h
    rw [mem]
    exact writeWords_canRead _ _ _ _ _ _ (r.stackRead p (inside p h))
  · intro p h
    rw [mem, frameMem, writeWords_canWrite]
    exact r.stackWrite p (inside p h)
  · rw [payload, mem]
    exact fun p h => writeWords_canRead _ _ _ _ _ _ (r.dataRead p h)
  · rw [payload, mem]
    intro p h
    rw [frameMem, writeWords_canWrite]
    exact r.dataWrite p h
  · rw [keys, mem]
    exact fun p h => writeWords_canRead _ _ _ _ _ _ (r.scheduleRead p h)

set_option maxRecDepth 8192 in
theorem encrypt_access_of_regions (base : BitVec 64) (s : Arm64.State) (r : Encrypt4Regions s)
    (pc : s.pc = CtrRoutine.encrypt.address base) (live : s.status = .Running)
    (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem) :
    EncryptFrameAccess s ∧ EncryptBodyAccess (encrypt4BodyEntry s) := by
  have frame := encrypt_frame_access_of_regions s r
  obtain ⟨_, _, status, _, _, cursor⟩ := encrypt4_entry_effect s frame
  have entry : runDecoded encryptEnterCode s = encrypt4BodyEntry s := by
    simp only [encryptEnterCode, Crypto.Poly1305.ARM64.run_append, encrypt4BodyEntry]
  have running : (runDecoded encryptEnterCode s).status = .Running := by rw [entry, status]; exact live
  have loaded := native_observed_fragment (routine := .encrypt) encrypt_replay_bound.1 (pc.trans (BitVec.add_zero _).symm) code running
  rw [entry] at loaded
  have atBody : (encrypt4BodyEntry s).pc = CtrRoutine.encrypt.address base + 0x24#64 := cursor.trans (congrArg (· + 0x24#64) pc)
  exact ⟨frame, encrypt_body_access_of_regions base _ (encrypt_body_regions s r) atBody loaded.done_running
    (loaded.keeps_code code) (loaded.keeps_literals literals)⟩

end Crypto.AES128CTR.ARM64
