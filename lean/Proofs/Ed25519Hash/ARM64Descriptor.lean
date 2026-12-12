import Proofs.Ed25519Hash.ARM64OpeningAdmission

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell runDecoded)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word writeWords_byte read64_byte read64_eq_of_cells)

def headerWord (words i : Nat) : BitVec 64 :=
  if i = 0 then 88 else if i = 1 then 24 else BitVec.ofNat 64 (8 * words)

def descriptorAddress (s : State) := s.sp - 336#64 + 208#64

private theorem header_memory (s : State) (words : Nat) (m : OpeningMemory s words) :
    (described s).mem = writeWords (savedMemory s) (descriptorAddress s) (headerWord words) 3 := by
  let grant := m.grants s words
  have e := enter_effect s grant.enter
  have h := header_effect (entered s) grant.header
  have count := h.2.2.2.2.1.symm.trans grant.placement.count
  change (runDecoded wrapperHeader (entered s)).mem = _
  rw [h.2.2.2.2.2.2.2.2, count, show (entered s).mem = savedMemory s from e.2.2.2.1,
    show (entered s).sp = s.sp - 336#64 from e.2.2.1]
  simp only [descriptorAddress, headerWord, writeWords, BitVec.add_assoc]
  rfl

private theorem descriptor_in_frame (s : State) :
    descriptorAddress s = (openingFrame s).base + 960#64 := by
  change s.sp - 336#64 + 208#64 = s.sp - 1088#64 + 960#64
  bv_omega

private theorem payload_address (s : State) (words : Nat) (m : OpeningMemory s words) :
    (described s).readReg64 .x11 = descriptorAddress s + 24#64 := by
  let grant := m.grants s words
  have e := enter_effect s grant.enter
  have h := header_effect (entered s) grant.header
  change (runDecoded wrapperHeader (entered s)).readReg64 .x11 = _
  rw [h.2.2.2.2.2.1, show (entered s).sp = s.sp - 336#64 from e.2.2.1]
  simp only [descriptorAddress, BitVec.add_assoc]
  rfl

private theorem descriptorSource (s : State) (words : Nat) (m : OpeningMemory s words) :
    (described s).readReg64 .x0 = s.readReg64 .x0 :=
  (header_effect (entered s) (m.grants s words).header).2.2.2.1.trans
    (enter_effect s (m.grants s words).enter).2.2.2.2.1

private theorem header_away (s : State) (words : Nat) (m : OpeningMemory s words) (p : BitVec 64)
    (away : ¬(regionSlice (openingFrame s) 960 24).Contains p) :
    (described s).mem.cells p = (savedMemory s).cells p := by
  have frameValid := stackRegion_valid _ _ m.space
  have headerFit : 960 + 24 ≤ (openingFrame s).bytes := by change 960 + 24 ≤ 1088; decide
  rw [header_memory s words m]
  apply writeWords_outside
  rw [descriptor_in_frame]
  exact caller_outside_delta (regionSlice (openingFrame s) 960 24)
    (regionSlice_valid _ _ _ frameValid headerFit) p away

private theorem header_outside (s : State) (words : Nat) (m : OpeningMemory s words)
    (p : BitVec 64) (away : ¬(openingFrame s).Contains p) :
    (described s).mem.cells p = s.mem.cells p := by
  have frameValid := stackRegion_valid _ _ m.space
  have outside : ¬(regionSlice (openingFrame s) 960 24).Contains p :=
    fun hit => away (regionSlice_inside _ _ _ frameValid (by decide : 960 + 24 ≤ 1088) p hit)
  exact (header_away s words m p outside).trans (saved_outside s p frameValid away)

private theorem copy_memory (s : State) (words : Nat) (m : OpeningMemory s words) :
    (copied s words).mem = writeWords (described s).mem (descriptorAddress s + 24#64)
      (fun i => (described s).mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i))) words := by
  change (copyPrefix (described s) words).mem = _
  rw [(prefix_effect _ _ (m.grants s words).placement _ le_rfl).memory]
  change writeWords _ ((described s).readReg64 .x11)
    (fun i => (described s).mem.read64 ((described s).readReg64 .x0 + BitVec.ofNat 64 (8 * i))) _ = _
  rw [payload_address s words m, descriptorSource s words m]

theorem initEntryMem (profile : LinkProfile) (s : State) (words : Nat) :
    (initEntry profile s words).mem = (copied s words).mem := rfl

private theorem copy_away (s : State) (words : Nat) (m : OpeningMemory s words) (p : BitVec 64)
    (away : ¬(regionSlice (openingFrame s) 984 (8 * words)).Contains p) :
    (copied s words).mem.cells p = (described s).mem.cells p := by
  have frameValid := stackRegion_valid _ _ m.space
  have within : 984 + 8 * words ≤ (openingFrame s).bytes := by
    change 984 + 8 * words ≤ 1088
    rcases m.length with rfl | rfl <;> decide
  rw [copy_memory s words m]
  apply writeWords_outside
  rw [descriptor_in_frame, BitVec.add_assoc]
  exact caller_outside_delta (regionSlice (openingFrame s) 984 (8 * words))
    (regionSlice_valid _ _ _ frameValid within) p away

theorem copied_outside (s : State) (words : Nat) (m : OpeningMemory s words)
    (p : BitVec 64) (away : ¬(openingFrame s).Contains p) :
    (copied s words).mem.cells p = s.mem.cells p := by
  have frameValid := stackRegion_valid _ _ m.space
  have within : 984 + 8 * words ≤ (openingFrame s).bytes := by
    change 984 + 8 * words ≤ 1088
    rcases m.length with rfl | rfl <;> decide
  exact (copy_away s words m p (fun hit =>
    away (regionSlice_inside _ _ _ frameValid within p hit))).trans (header_outside s words m p away)

def savedExtent (s : State) := regionSlice (openingFrame s) 1056 32

theorem copied_saved (s : State) (words : Nat) (m : OpeningMemory s words)
    (p : BitVec 64) (inside : (savedExtent s).Contains p) :
    (copied s words).mem.cells p = (savedMemory s).cells p := by
  have v := stackRegion_valid _ _ m.space
  have fits : 984 + 8 * words ≤ 1056 := by rcases m.length with rfl | rfl <;> decide
  exact (copy_away s words m p (fun hit => Crypto.HMACSHA256.regionSlices_disjoint _
    984 (8 * words) 1056 32 v fits (by decide : 1056 + 32 ≤ 1088) p ⟨hit, inside⟩)).trans
    (header_away s words m p (fun hit => Crypto.HMACSHA256.regionSlices_disjoint _
      960 24 1056 32 v (by decide) (by decide : 1056 + 32 ≤ 1088) p ⟨hit, inside⟩))

private theorem copy_header_word (s : State) (words : Nat) (m : OpeningMemory s words)
    (i : Nat) (fit : i < 3) :
    (copied s words).mem.read64 (descriptorAddress s + BitVec.ofNat 64 (8 * i)) = headerWord words i := by
  have same :
      (copied s words).mem.read64 (descriptorAddress s + BitVec.ofNat 64 (8 * i)) =
        (described s).mem.read64 (descriptorAddress s + BitVec.ofNat 64 (8 * i)) := by
    apply read64_eq_of_cells
    intro j
    rw [copy_memory s words m]
    apply writeWords_outside
    have addr :
        (descriptorAddress s + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val -
          (descriptorAddress s + 24#64)) = BitVec.ofNat 64 (8 * i + j.val) - 24#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      bv_omega
    rw [addr, BitVec.toNat_sub]
    have room : 8 * i + j.val < 24 := by have := j.isLt; omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * i + j.val < 2 ^ 64 by omega)]
    change 8 * words ≤ (2 ^ 64 - 24 + (8 * i + j.val)) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    rcases m.length with rfl | rfl <;> omega
  rw [same, header_memory s words m]
  exact writeWords_word _ _ _ _ _ fit (by decide)

theorem copied_descriptor (s : State) (words : Nat) (m : OpeningMemory s words)
    (bytes : ByteArray) (width : bytes.size = 8 * words)
    (prefixBytes : ∀ i : Fin bytes.size, s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) =
      bytes[i.val]!.toBitVec) :
    EncodedByteList (copied s words).mem (descriptorAddress s) (prefixDescriptor bytes) := by
  constructor
  · simpa [headerWord, prefixDescriptor] using copy_header_word s words m 0 (by decide)
  · exact copy_header_word s words m 1 (by decide)
  · simpa [headerWord, prefixDescriptor, width] using copy_header_word s words m 2 (by decide)
  · intro i
    change Fin bytes.size at i
    let index := i.val / 8
    let byte : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
    have reconstruct : 8 * index + byte.val = i.val := Nat.div_add_mod _ _
    have fits : index < words := by
      have bound : i.val < 8 * words := by simpa only [← width] using i.isLt
      omega
    have wordBound : 8 * words < 2^64 := by rcases m.length with rfl | rfl <;> decide
    change (copied s words).mem.read8 (descriptorAddress s + BitVec.ofNat 64 (24 + i.val)) = _
    rw [copy_memory s words m]
    have baseAddress :
        descriptorAddress s + BitVec.ofNat 64 (24 + i.val) =
          descriptorAddress s + 24#64 + BitVec.ofNat 64 (8 * index) + BitVec.ofNat 64 byte.val := by
      rw [show i.val = 8 * index + byte.val from reconstruct.symm]
      simp only [BitVec.ofNat_add, BitVec.add_assoc]
    rw [baseAddress, writeWords_byte _ _ _ _ _ byte fits wordBound, read64_byte,
      BitVec.add_assoc, ← BitVec.ofNat_add, reconstruct]
    have present := caller_region_contains_offset (prefixRegion s words) m.prefixValid i.val (by
      change i.val < 8 * words
      simpa only [← width] using i.isLt)
    exact (read8_of_cell _ (header_outside s words m _ (fun hit => m.prefixFrame _ ⟨hit, present⟩))).trans
      (prefixBytes i)

end Crypto.Ed25519.Hash.ARM64
