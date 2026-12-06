import Proofs.Ed25519PublicKey.RISCV64CallerSHAUpdateText

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

private theorem updateSaveParts :
    seedUpdateSaveImage ++ Crypto.SHA512SeedImage.RISCV64.update.drop 14 = Crypto.SHA512SeedImage.RISCV64.update :=
  List.take_append_drop 14 _

structure SHAUpdateSaveMemory (s : CPU) : Prop where
  text : CallerText Crypto.SHA512SeedImage.RISCV64.update s.pc 208 s
  pcEven : s.pc.toNat % 2 = 0
  stackWordAligned : (savedBase s).toNat % 8 = 0
  stackRAM : RAMWindow (savedBase s) 104
  stackWrite : s.mem.canWrite (savedBase s) 104 = true

theorem seedFrameSave_rights (s : CPU) (stackWordAligned : (savedBase s).toNat % 8 = 0)
    (stackRAM : RAMWindow (savedBase s) 104) (stackWrite : s.mem.canWrite (savedBase s) 104 = true) (a : Access)
    (present : a ∈ dataEvents (callerEnter 0) s) :
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [caller_enter_data] at present
  obtain ⟨slot, member, rfl⟩ := List.mem_map.mp present
  have bound : slot.index < 13 := by
    have checked : List.all frameSlots (fun item : FrameSlot => decide (item.index < 13)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checked slot member)
  have shape : reservedStack s 0 + savedOffset 0 slot = savedBase s + BitVec.ofNat 64 (8 * slot.index) := by
    simp [reservedStack, savedBase, savedOffset]
  simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq, shape]
  have offsetAligned : (BitVec.ofNat 64 (8 * slot.index)).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat]
    omega
  refine ⟨⟨aligned_add _ _ stackWordAligned offsetAligned, ?_⟩,
    stackRAM.offset (k := 8 * slot.index) (size := 8) (by omega) (by decide)⟩
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff _ _ _ _).mp stackWrite _ (by omega)

set_option maxRecDepth 8192 in
theorem seedUpdateSave_fromMemory (s : CPU) (entry : SHAUpdateSaveMemory s) :
    SegmentAccess seedUpdateSaveImage (callerEnter 0) s (seedUpdateEntered s) := by
  exact segmentFromLoadedText s.pc [] seedUpdateSaveImage (Crypto.SHA512SeedImage.RISCV64.update.drop 14)
    (callerEnter 0) (by simp [byteLength]) entry.pcEven (by rw [List.nil_append, updateSaveParts]; exact entry.text.loaded)
    208 entry.text.ram entry.text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (seedFrameSave_rights s entry.stackWordAligned entry.stackRAM entry.stackWrite a h).1) (fun a h => (seedFrameSave_rights s entry.stackWordAligned entry.stackRAM entry.stackWrite a h).2)

end Crypto.Ed25519.PublicKey.RISCV64
