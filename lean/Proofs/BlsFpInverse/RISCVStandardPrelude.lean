import Proofs.BlsFpInverse.RISCVStandardPowerGeometry
import Proofs.BlsFpInverse.RISCVStandardImageParts
import Proofs.BlsFpInverse.RISCVStandardSegments
import Proofs.Poly1305.RISCV64MacStart

namespace Crypto.BlsFpInverse.RISCV64.Standard

open Crypto.BlsFpInverse.Standard

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_write)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem prelude_span : byteLength preludeImage = 46 := by decide +kernel

theorem prelude_checked : checkFragment preludeImage 0 entry = true := by decide +kernel

theorem entry_frame_code : entry = callerEnter 0 ++ arguments := by decide +kernel

private theorem no_argument_data (s : CPU) : dataEvents arguments s = [] := rfl

private theorem entry_events (s : CPU) (a : Access) (present : a ∈ dataEvents entry s) :
    ∃ slot ∈ frameSlots, a = .write ((savedArea s).base + BitVec.ofNat 64 (8 * slot.index)) .double := by
  rw [entry_frame_code, dataEvents_append, no_argument_data, List.append_nil, caller_enter_data] at present
  obtain ⟨slot, seen, same⟩ := List.mem_map.mp present
  refine ⟨slot, seen, same.symm.trans ?_⟩
  rw [saved_base]
  simp only [reservedStack, savedOffset, Nat.zero_add, BitVec.sub_eq_add_neg]

theorem slot_index (slot : FrameSlot) (seen : slot ∈ frameSlots) : slot.index < 13 := by
  have checked : (frameSlots.all fun slot => decide (slot.index < 13)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked slot seen)

theorem saved_valid {base : Addr} (c : Invocation base) : (savedArea c.cpu).Valid :=
  regionSlice_valid _ _ _ c.frame_valid (by change 1008 + 104 ≤ 1120; decide)

theorem saved_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (savedArea c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.frame_valid (by change 1008 + 104 ≤ 1120; decide) p

theorem saved_aligned {base : Addr} (c : Invocation base) : (savedArea c.cpu).base.toNat % 8 = 0 := by
  rw [saved_base, BitVec.toNat_sub]
  have align := c.stackAligned
  change ((2^64 - 112 + (c.cpu.reg 2#5).toNat) % 2^64) % 8 = 0
  omega

private theorem entry_permitted {base : Addr} (c : Invocation base)
    (a : Access) (member : a ∈ dataEvents entry c.cpu) : a.permitted c.cpu.mem = true := by
  obtain ⟨slot, seen, rfl⟩ := entry_events c.cpu a member
  have fit := slot_index slot seen
  have aligned :
      ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * slot.index)).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have root := saved_aligned c
    omega
  simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
  refine ⟨aligned, ?_⟩
  exact caller_region_write _ _ (saved_valid c)
    (fun p h => c.stackWrite p (saved_inside c p h)) _ _ (by change 8 * slot.index + 8 ≤ 104; omega)

private theorem entry_ram {base : Addr} (c : Invocation base)
    (a : Access) (member : a ∈ dataEvents entry c.cpu) : RAMWindow a.span.1 a.span.2 := by
  obtain ⟨slot, seen, rfl⟩ := entry_events c.cpu a member
  have fit := slot_index slot seen
  change RAMWindow ((frame c.cpu).base + 1008#64 + BitVec.ofNat 64 (8 * slot.index)) 8
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 1008 = 1008#64 from rfl, ← BitVec.ofNat_add]
  exact c.stackRAM.offset (k := 1008 + 8 * slot.index) (size := 8) (by omega) (by decide)

theorem prelude_access {base : Addr} (c : Invocation base) :
    SegmentAccess preludeImage entry c.cpu (entered c.cpu) := by
  have image : loaded ([] ++ preludeImage ++ riscvInstructions.drop 20) base c.cpu := by
    rw [List.nil_append, preludeImage, List.take_append_drop]
    exact c.inverseCode
  have even : c.cpu.pc.toNat % 2 = 0 := c.pc.symm ▸ c.codeAligned
  exact segmentFromLoadedText base [] preludeImage (riscvInstructions.drop 20) entry
    (by change c.cpu.pc = base + 0#64; rw [BitVec.add_zero]; exact c.pc) even image _ c.inversePlacement.window c.inversePlacement.executable
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (entry_permitted c) (entry_ram c)

theorem prelude_replay {base : Addr} (c : Invocation base) :
    ∃ events, Replay preludeImage c.cpu.pc c.cpu entry events (entered c.cpu) := by
  let access := prelude_access c
  exact fragment_replay prelude_checked (by simp) access.imageBytes access.executable access.grants

end Crypto.BlsFpInverse.RISCV64.Standard
