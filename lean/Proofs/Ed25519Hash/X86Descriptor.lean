import Proofs.Ed25519Hash.X86OpeningAdmission

namespace Crypto.Ed25519.Hash.X86_64

open Crypto.Baseline
open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Crypto.X86_64 (byteView byteView_read byteView_read64 byteView_write64)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word writeWords_byte read64_byte read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (store64_outside)

def headerWord (words i : Nat) : Val :=
  if i = 0 then 88 else if i = 1 then 24 else BitVec.ofNat 64 (8 * words)

def descriptorAddress (s : Cpu) := s.regs.get .rsp - 328#64 + 208#64

private theorem descriptor_in_frame (s : Cpu) :
    descriptorAddress s = (openingFrame s).base + 984#64 := by
  change s.regs.get .rsp - 328#64 + 208#64 = s.regs.get .rsp - 1104#64 + 984#64
  bv_omega

private theorem payload_address {profile base rights s words} (m : OpeningMemory profile base rights s words) :
    prefixDestination (described s) = descriptorAddress s + 24#64 := by
  rw [prefixDestination, (headerView m).stack, descriptorAddress, BitVec.add_assoc]
  rfl

private theorem header_memory {profile base rights s words} (m : OpeningMemory profile base rights s words) :
    byteView (described s).mem = writeWords (byteView (savedMemory s)) (descriptorAddress s) (headerWord words) 3 := by
  have e := enter_effect s m.live
  have h := header_effect (entered s) (show (entered s).ms = none from e.1)
  have count := h.2.2.2.2.2.2.2.1.symm.trans (headerView m).count
  change byteView (run wrapperHeader (entered s)).mem = _
  have sp : (entered s).regs.get .rsp = s.regs.get .rsp - 328#64 := by
    rw [show (entered s).regs = _ from e.2.2.1, Regs.get_set_same]
  rw [h.2.2.2.2.2.2.2.2, count, sp, show (entered s).mem = savedMemory s from e.2.2.2]
  simp only [descriptorAddress, headerWord, writeWords, byteView_write64, BitVec.add_assoc]
  rfl

private theorem saved_outside {profile base rights s words} (m : OpeningMemory profile base rights s words) (p : Val)
    (away : ¬(openingFrame s).Contains p) : (savedMemory s).read p = s.mem.read p := by
  have valid := stackRegion_valid _ _ m.stackSpace
  have outside (off : Nat) (fits : off + 8 ≤ 1104) : 8 ≤ (p - (regionSlice (openingFrame s) off 8).base).toNat := by
    apply caller_outside_delta _ (regionSlice_valid _ _ _ valid fits)
    exact fun hit => away (regionSlice_inside _ _ _ valid fits _ hit)
  have addr1 : (regionSlice (openingFrame s) 1096 8).base = s.regs.get .rsp - 8#64 := by
    change s.regs.get .rsp - 1104#64 + 1096#64 = _
    bv_omega
  have addr2 : (regionSlice (openingFrame s) 1088 8).base = s.regs.get .rsp - 16#64 := by
    change s.regs.get .rsp - 1104#64 + 1088#64 = _
    bv_omega
  rw [savedMemory, store64_outside _ _ _ _ (addr2 ▸ outside 1088 (by decide)),
    store64_outside _ _ _ _ (addr1 ▸ outside 1096 (by decide))]

private theorem header_away {profile base rights s words} (m : OpeningMemory profile base rights s words) (p : BitVec 64)
    (away : ¬(regionSlice (openingFrame s) 984 24).Contains p) :
    (byteView (described s).mem).cells p = (byteView (savedMemory s)).cells p := by
  have frameValid := stackRegion_valid _ _ m.stackSpace
  have headerFit : 984 + 24 ≤ (openingFrame s).bytes := by change 984 + 24 ≤ 1104; decide
  rw [header_memory m]
  apply writeWords_outside
  rw [descriptor_in_frame]
  exact caller_outside_delta (regionSlice (openingFrame s) 984 24)
    (regionSlice_valid _ _ _ frameValid headerFit) p away

private theorem header_outside {profile base rights s words} (m : OpeningMemory profile base rights s words)
    (p : BitVec 64) (away : ¬(openingFrame s).Contains p) :
    (byteView (described s).mem).cells p = (byteView s.mem).cells p := by
  have frameValid := stackRegion_valid _ _ m.stackSpace
  have outside : ¬(regionSlice (openingFrame s) 984 24).Contains p :=
    fun hit => away (regionSlice_inside _ _ _ frameValid (by decide : 984 + 24 ≤ 1104) p hit)
  exact (header_away m p outside).trans (congrArg (fun v => some (none, v)) (saved_outside m p away))

private theorem copy_memory {profile base rights s words} (m : OpeningMemory profile base rights s words) :
    byteView (copied s words).mem = writeWords (byteView (described s).mem) (descriptorAddress s + 24#64)
      (fun i => (byteView (described s).mem).read64 (s.regs.get .rdi + BitVec.ofNat 64 (8 * i))) words := by
  change byteView (copyPrefix (described s) words).mem = _
  rw [(prefix_effect _ _ m.placement.copy _ le_rfl).memory, payload_address m]
  apply congrArg (fun f => writeWords (byteView (described s).mem) (descriptorAddress s + 24#64) f words)
  funext i
  unfold inputWord prefixSource
  rw [(headerView m).prefixPtr, byteView_read64]

private theorem copy_away {profile base rights s words} (m : OpeningMemory profile base rights s words) (p : BitVec 64)
    (away : ¬(regionSlice (openingFrame s) 1008 (8 * words)).Contains p) :
    (byteView (copied s words).mem).cells p = (byteView (described s).mem).cells p := by
  have frameValid := stackRegion_valid _ _ m.stackSpace
  have within : 1008 + 8 * words ≤ (openingFrame s).bytes := by
    change 1008 + 8 * words ≤ 1104
    rcases m.wordsFit with rfl | rfl <;> decide
  rw [copy_memory m]
  apply writeWords_outside
  rw [descriptor_in_frame, BitVec.add_assoc]
  exact caller_outside_delta (regionSlice (openingFrame s) 1008 (8 * words))
    (regionSlice_valid _ _ _ frameValid within) p away

theorem copied_outside {profile base rights s words} (m : OpeningMemory profile base rights s words)
    (p : BitVec 64) (away : ¬(openingFrame s).Contains p) :
    (byteView (copied s words).mem).cells p = (byteView s.mem).cells p := by
  have frameValid := stackRegion_valid _ _ m.stackSpace
  have within : 1008 + 8 * words ≤ (openingFrame s).bytes := by
    change 1008 + 8 * words ≤ 1104
    rcases m.wordsFit with rfl | rfl <;> decide
  exact (copy_away m p (fun hit =>
    away (regionSlice_inside _ _ _ frameValid within p hit))).trans (header_outside m p away)

def savedExtent (s : Cpu) := regionSlice (openingFrame s) 1088 16

theorem copied_saved {profile base rights s words} (m : OpeningMemory profile base rights s words)
    (p : BitVec 64) (inside : (savedExtent s).Contains p) :
    (byteView (copied s words).mem).cells p = (byteView (savedMemory s)).cells p := by
  have v := stackRegion_valid _ _ m.stackSpace
  have fits : 1008 + 8 * words ≤ 1088 := by rcases m.wordsFit with rfl | rfl <;> decide
  exact (copy_away m p (fun hit => Crypto.HMACSHA256.regionSlices_disjoint _
    1008 (8 * words) 1088 16 v fits (by decide : 1088 + 16 ≤ 1104) p ⟨hit, inside⟩)).trans
    (header_away m p (fun hit => Crypto.HMACSHA256.regionSlices_disjoint _
      984 24 1088 16 v (by decide) (by decide : 1088 + 16 ≤ 1104) p ⟨hit, inside⟩))

private theorem copy_header_word {profile base rights s words} (m : OpeningMemory profile base rights s words)
    (i : Nat) (fit : i < 3) :
    (byteView (copied s words).mem).read64 (descriptorAddress s + BitVec.ofNat 64 (8 * i)) = headerWord words i := by
  have same :
      (byteView (copied s words).mem).read64 (descriptorAddress s + BitVec.ofNat 64 (8 * i)) =
        (byteView (described s).mem).read64 (descriptorAddress s + BitVec.ofNat 64 (8 * i)) := by
    apply read64_eq_of_cells
    intro j
    rw [copy_memory m]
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
    rcases m.wordsFit with rfl | rfl <;> omega
  rw [same, header_memory m]
  exact writeWords_word _ _ _ _ _ fit (by decide)

theorem copied_descriptor {profile base rights s words} (m : OpeningMemory profile base rights s words)
    (bytes : ByteArray) (width : bytes.size = 8 * words)
    (prefixBytes : ∀ i : Fin bytes.size, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) =
      bytes[i.val]!.toBitVec) :
    EncodedByteList (byteView (copied s words).mem) (descriptorAddress s) (prefixDescriptor bytes) := by
  constructor
  · simpa [headerWord, prefixDescriptor] using copy_header_word m 0 (by decide)
  · exact copy_header_word m 1 (by decide)
  · simpa [headerWord, prefixDescriptor, width] using copy_header_word m 2 (by decide)
  · intro i
    change Fin bytes.size at i
    let index := i.val / 8
    let byte : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
    have reconstruct : 8 * index + byte.val = i.val := Nat.div_add_mod _ _
    have fits : index < words := by
      have bound : i.val < 8 * words := by simpa only [← width] using i.isLt
      omega
    have wordBound : 8 * words < 2^64 := by rcases m.wordsFit with rfl | rfl <;> decide
    change (byteView (copied s words).mem).read8 (descriptorAddress s + BitVec.ofNat 64 (24 + i.val)) = _
    rw [copy_memory m]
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
    exact (read8_of_cell _ (header_outside m _ (fun hit => m.prefixFrame _ ⟨hit, present⟩))).trans
      (prefixBytes i)

end Crypto.Ed25519.Hash.X86_64
