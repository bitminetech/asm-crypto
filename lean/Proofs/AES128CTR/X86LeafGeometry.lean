import Proofs.AES128CTR.X86CalleeRegions
import Proofs.AES128CTR.RegionGeometry

namespace Crypto.AES128CTR.X86_64

set_option maxRecDepth 8192

open X86
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

def planeRegion (ptr : Val) : Region := ⟨ptr, 64⟩
def bitsliceFrameRegion (s : Cpu) : Region := ⟨leafStack s, 40⟩
def sboxFrameRegion (s : Cpu) : Region := ⟨sboxStack s, 360⟩
def mixScratchRegion (s : Cpu) : Region := planeRegion (mixStack s)
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

theorem plane_region_byte (p : Val) (valid : (planeRegion p).Valid) (i j : Fin 8) :
    (planeRegion p).Contains (laneAddress p i + BitVec.ofNat 64 j.val) := by
  rw [laneAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid (8 * i.val + j.val) (by change _ < 64; have := i.isLt; have := j.isLt; omega)

theorem plane_region_outside {p : Val} {r : Region} (valid : (planeRegion p).Valid)
    (frame : r.Valid) (apart : (planeRegion p).Disjoint r) (i j : Fin 8) :
    r.bytes ≤ (laneAddress p i + BitVec.ofNat 64 j.val - r.base).toNat :=
  caller_outside_delta _ frame _ (fun hit => apart _ ⟨plane_region_byte p valid i j, hit⟩)

theorem ctr_code_address {base : Val} (image : canonicalSpan base (literalsOffset + literals.size))
    (off : Nat) (within : off ≤ literalsOffset + literals.size) :
    canonical (base + BitVec.ofNat 64 off) = true :=
  image off within

theorem bitslice_branches_of_image {base : Val} (image : canonicalSpan base (literalsOffset + literals.size)) :
    BitsliceBranches base :=
  ⟨image _ (by decide), image _ (by decide)⟩

theorem mix_targets_of_image {base : Val} (image : canonicalSpan base (literalsOffset + literals.size)) :
    MixTargets base :=
  ⟨image _ (by decide), image _ (by decide), image _ (by decide), image _ (by decide), image _ (by decide)⟩

theorem encrypt_round_targets_of_image {base : Val} (image : canonicalSpan base (literalsOffset + literals.size)) :
    EncryptRoundTargets base := by
  refine ⟨image _ (by decide), ?_, image _ (by decide), image _ (by decide), image _ (by decide), image _ (by decide)⟩
  intro off fit
  rw [← show BitVec.ofNat 64 125 = 125#64 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  have within : sboxOffset + (125 + ((sboxOperations.map sboxSpan).sum + 29)) ≤ literalsOffset + literals.size :=
    by decide +kernel
  exact image _ (by omega)

set_option maxRecDepth 8192 in
theorem bitslice_separation_of_regions (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 bitsliceOffset)
    (frame : (bitsliceFrameRegion s).Valid) (data : (planeRegion (s.regs.get .rdi)).Valid)
    (literals : (literalRegion base).Valid)
    (frameData : (bitsliceFrameRegion s).Disjoint (planeRegion (s.regs.get .rdi)))
    (frameLiterals : (bitsliceFrameRegion s).Disjoint (literalRegion base))
    (directionValid : (⟨s.regs.get .rsi, 8⟩ : Region).Valid)
    (frameDirection : (bitsliceFrameRegion s).Disjoint ⟨s.regs.get .rsi, 8⟩) :
    BitsliceLeafSeparation s := by
  let written := regionSlice (bitsliceFrameRegion s) 0 32
  have valid : written.Valid := regionSlice_valid _ _ _ frame (by change _ ≤ 40; decide)
  have inside := regionSlice_inside (bitsliceFrameRegion s) 0 32 frame (by change _ ≤ 40; decide)
  have addr : written.base = leafStack s := by simp [written, regionSlice, bitsliceFrameRegion]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    rw [← addr]
    exact plane_region_outside data valid (disjoint_subsets (regions_disjoint_swap frameData) (fun _ h => h) inside) i j
  · intro j
    rw [← addr]
    exact region_byte_outside directionValid valid
      (disjoint_subsets (regions_disjoint_swap frameDirection) (fun _ h => h) inside) j.val j.isLt
  · intro i j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact region_byte_outside frame data frameData _ (by change 8 * i.val + j.val < 40; have := i.isLt; have := j.isLt; omega)
  · intro p member j
    have low : literalsOffset ≤ p := by
      rcases List.mem_append.mp member with bit | byte
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp bit
        unfold bitMaskOffset
        omega
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp byte
        unfold byteMaskOffset
        omega
    have fit : p + j.val - literalsOffset < (literalRegion base).bytes := by
      have byte := j.isLt
      change p + j.val - literalsOffset < 168
      rcases List.mem_append.mp member with bit | byte
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp bit
        have := i.isLt
        unfold bitMaskOffset
        omega
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp byte
        have := i.isLt
        unfold byteMaskOffset
        omega
    have away := region_byte_outside literals valid
      (disjoint_subsets (regions_disjoint_swap frameLiterals) (fun _ h => h) inside) _ fit
    rw [pc, BitVec.add_sub_cancel, BitVec.add_assoc, ← BitVec.ofNat_add, ← addr]
    change written.bytes ≤ (base + BitVec.ofNat 64 (p + (j : Nat)) - written.base).toNat
    simpa only [literalRegion, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega : literalsOffset ≤ p + j.val)] using away

theorem sbox_separation_of_regions (s : Cpu)
    (frame : (sboxFrameRegion s).Valid) (data : (planeRegion (s.regs.get .rdi)).Valid)
    (apart : (sboxFrameRegion s).Disjoint (planeRegion (s.regs.get .rdi))) : SboxLeafSeparation s := by
  let written := regionSlice (sboxFrameRegion s) 0 352
  let saved := regionSlice (sboxFrameRegion s) 320 40
  have valid : written.Valid := regionSlice_valid _ _ _ frame (by change _ ≤ 360; decide)
  have savedValid : saved.Valid := regionSlice_valid _ _ _ frame (by change _ ≤ 360; decide)
  have writeBase : written.base = sboxStack s := by simp [written, regionSlice, sboxFrameRegion]
  have saveBase : saved.base = leafStack s := BitVec.sub_add_cancel _ _
  constructor
  · intro i j
    rw [← writeBase]
    exact plane_region_outside data valid (disjoint_subsets (regions_disjoint_swap apart) (fun _ h => h)
      (regionSlice_inside _ _ _ frame (by change _ ≤ 360; decide))) i j
  · intro i j
    rw [← saveBase, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact region_byte_outside savedValid data (disjoint_subsets apart
      (regionSlice_inside _ _ _ frame (by change _ ≤ 360; decide)) (fun _ h => h)) _
      (by change 8 * i.val + j.val < 40; have := i.isLt; have := j.isLt; omega)

set_option maxRecDepth 8192 in
theorem mix_access_of_regions (base : Val) (s : Cpu) (live : s.ms = none)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base s.mem)
    (data : (planeRegion (s.regs.get .rdi)).Valid) (key : (planeRegion (s.regs.get .rsi)).Valid)
    (scratch : (mixScratchRegion s).Valid) (link : (linkRegion s).Valid) (literals : (literalRegion base).Valid)
    (scratchData : (mixScratchRegion s).Disjoint (planeRegion (s.regs.get .rdi)))
    (keyData : (planeRegion (s.regs.get .rsi)).Disjoint (planeRegion (s.regs.get .rdi)))
    (keyScratch : (planeRegion (s.regs.get .rsi)).Disjoint (mixScratchRegion s))
    (linkData : (linkRegion s).Disjoint (planeRegion (s.regs.get .rdi)))
    (linkScratch : (linkRegion s).Disjoint (mixScratchRegion s))
    (literalsData : (literalRegion base).Disjoint (planeRegion (s.regs.get .rdi)))
    (literalsScratch : (literalRegion base).Disjoint (mixScratchRegion s)) : MixLeafAccess base s := by
  let entry := mixEntry s
  have regs := (mix_enter_effect s live).1
  have output : entry.regs.get .rdi = s.regs.get .rdi := by
    rw [show entry.regs = _ from regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rdi),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)]
  have stack : entry.regs.get .rsp = mixStack s := by
    rw [show entry.regs = _ from regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp), Regs.get_set_same]
  refine ⟨loaded_rows_literals base s.mem loaded, loaded_rotation_literals base s.mem loaded,
    mix_targets_of_image image, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro _
    rw [show (mixEntry s).regs.get .rdi = _ from output, show (mixEntry s).regs.get .rsp = _ from stack]
    refine ⟨?_, ?_⟩
    · intro i j k
      exact regions_lane_outside data scratch (regions_disjoint_swap scratchData) i j k
        (by change 64 ≤ 64; decide) (by change 64 ≤ 64; decide)
    · intro i j k
      exact regions_lane_outside scratch data scratchData i j k (by change 64 ≤ 64; decide) (by change 64 ≤ 64; decide)
  · intro off fit
    change 64 ≤ (base + BitVec.ofNat 64 (literalsOffset + off) - entry.regs.get .rdi).toNat
    rw [output, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact region_byte_outside literals data literalsData off (by change off < 168; omega)
  · intro _ off fit
    change 64 ≤ (base + BitVec.ofNat 64 (literalsOffset + off) - entry.regs.get .rsp).toNat
    rw [stack, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact region_byte_outside literals scratch literalsScratch off (by change off < 168; omega)
  · intro i j
    refine ⟨?_, fun _ => ?_⟩
    · rw [output]; exact plane_region_outside key data keyData i j
    · rw [stack]; exact plane_region_outside key scratch keyScratch i j
  · intro j
    refine ⟨?_, fun _ => ?_⟩
    · rw [output]; exact region_byte_outside link data linkData j.val j.isLt
    · rw [stack]; exact region_byte_outside link scratch linkScratch j.val j.isLt

end Crypto.AES128CTR.X86_64
