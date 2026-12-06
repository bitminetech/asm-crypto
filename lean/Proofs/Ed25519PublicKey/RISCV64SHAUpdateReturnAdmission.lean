import Proofs.Ed25519PublicKey.RISCV64CallerSHACopyAdmission
import Proofs.Poly1305.RISCV64MacFinish

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.ARM64.Imported (caller_read_of_bytes)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.update

structure SHAUpdateReturnMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base 208 s
  pc : s.pc = base + 176#64
  even : s.pc.toNat % 2 = 0
  stackAligned : (s.reg 2#5).toNat % 8 = 0
  stackRAM : RAMWindow (s.reg 2#5) 104
  readable : ∀ j < 104, s.mem.canRead (s.reg 2#5 + BitVec.ofNat 64 j) 1 = true

set_option maxRecDepth 8192 in
theorem seedUpdateReturn_fromMemory {base : Addr} {s : CPU} (entry : SHAUpdateReturnMemory base s) :
    SegmentAccess seedUpdateReturnImage (callerLeave 0) s (execute (callerLeave 0) s) := by
  have split : image.take 61 ++ seedUpdateReturnImage = image := List.take_append_drop 61 _
  have grants (a : Access) (h : a ∈ dataEvents (callerLeave 0) s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [caller_return_events] at h
    obtain ⟨slot, member, rfl⟩ := List.mem_map.mp h
    have checked : List.all frameSlots (fun slot : FrameSlot => decide (slot.index < 13)) = true := by decide +kernel
    have fit := of_decide_eq_true (List.all_eq_true.mp checked slot member)
    have pos : frameSlotAddress 0 s slot = s.reg 2#5 + BitVec.ofNat 64 (8 * slot.index) := by
      simp [frameSlotAddress, savedOffset]
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq, pos]
    have aligned : (BitVec.ofNat 64 (8 * slot.index)).toNat % 8 = 0 := by
      rw [BitVec.toNat_ofNat]
      omega
    refine ⟨⟨aligned_add _ _ entry.stackAligned aligned, ?_⟩,
      entry.stackRAM.offset (k := 8 * slot.index) (size := 8) (by omega) (by decide)⟩
    apply caller_read_of_bytes
    intro j h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.readable _ (by omega)
  exact segmentFromLoadedText base (image.take 61) seedUpdateReturnImage [] (callerLeave 0)
    entry.pc entry.even (by rw [List.append_nil, split]; exact entry.text.loaded) 208 entry.text.ram entry.text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun a h => (grants a h).1) (fun a h => (grants a h).2)

end Crypto.Ed25519.PublicKey.RISCV64
