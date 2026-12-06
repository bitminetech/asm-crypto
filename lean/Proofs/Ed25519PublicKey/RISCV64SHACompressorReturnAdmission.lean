import Proofs.Ed25519PublicKey.RISCV64CallerSHAFeed

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.blocks

structure SHACompressorReturnMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base 1536 s
  pc : s.pc = base + 1476#64
  even : s.pc.toNat % 2 = 0
  ram : RAMWindow (s.reg 2#5 + 640#64) 104
  aligned : (s.reg 2#5 + 640#64).toNat % 8 = 0
  read : ∀ j < 104, s.mem.canRead (s.reg 2#5 + 640#64 + BitVec.ofNat 64 j) 1 = true

private theorem compressorReturn_data (s : CPU) :
    dataEvents (wideLeave 640) s = frameSlots.map (fun slot => .read (frameSlotAddress 640 s slot) .double) := by
  unfold wideLeave
  rw [wideFrameEvents (s := s) (t := s) ⟨rfl, rfl⟩ _ (by decide +kernel), caller_return_events]

set_option maxRecDepth 8192 in
theorem seedSHACompressorReturn_fromMemory {base : Addr} {s : CPU} (entry : SHACompressorReturnMemory base s) :
    SegmentAccess blockReturnImage (wideLeave 640) s (execute (wideLeave 640) s) := by
  have split : image.take 419 ++ blockReturnImage ++ image.drop 434 = image := by decide +kernel
  have grants (a : Access) (h : a ∈ dataEvents (wideLeave 640) s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [compressorReturn_data] at h
    obtain ⟨slot, member, rfl⟩ := List.mem_map.mp h
    have checked : List.all frameSlots (fun slot : FrameSlot => decide (slot.index < 13)) = true := by decide +kernel
    have fit := of_decide_eq_true (List.all_eq_true.mp checked slot member)
    have pos : frameSlotAddress 640 s slot = s.reg 2#5 + 640#64 + wordOffset slot.index := by
      unfold frameSlotAddress savedOffset wordOffset
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq, pos]
    have even : (wordOffset slot.index).toNat % 8 = 0 := by
      rw [wordOffset, BitVec.toNat_ofNat]
      omega
    refine ⟨⟨aligned_add _ _ entry.aligned even, ?_⟩,
      entry.ram.offset (k := 8 * slot.index) (size := 8) (by omega) (by decide)⟩
    apply shaReadFromBytes
    intro j bound
    rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.read _ (by omega)
  exact segmentFromLoadedText base (image.take 419) blockReturnImage (image.drop 434) (wideLeave 640)
    entry.pc entry.even (by rw [split]; exact entry.text.loaded) 1536 entry.text.ram entry.text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun a h => (grants a h).1) (fun a h => (grants a h).2)

end Crypto.Ed25519.PublicKey.RISCV64
