import Proofs.Ed25519PublicKey.RISCV64WideFrameEvents
import Proofs.Ed25519PublicKey.RISCV64SHACompressorDispatch

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.Keccak256 (byteLength)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.blocks

private theorem wideSave_dataEvents (s : CPU) :
    dataEvents (wideEnter 640) s = dataEvents (callerEnter 0) s := by
  unfold wideEnter
  rw [wideFrameEvents (s := s) (t := s) ⟨rfl, rfl⟩ _ (by decide +kernel), caller_enter_data, caller_enter_data]
  apply List.map_congr_left
  intro slot _
  have addr : reservedStack s 640 + savedOffset 640 slot = reservedStack s 0 + savedOffset 0 slot := by
    unfold savedOffset
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    have base : reservedStack s 640 + BitVec.ofNat 64 640 = savedBase s := local_saved_base s
    rw [base]
    simp [reservedStack, savedBase]
  rw [addr]

structure SHACompressorSaveMemory (s : CPU) : Prop where
  text : CallerText image s.pc 1536 s
  even : s.pc.toNat % 2 = 0
  aligned : (savedBase s).toNat % 8 = 0
  frame : RAMWindow (savedBase s) 104
  write : s.mem.canWrite (savedBase s) 104 = true

set_option maxRecDepth 8192 in
theorem seedCompressorSave_fromMemory (s : CPU) (entry : SHACompressorSaveMemory s) :
    SegmentAccess blockSaveImage (wideEnter 640) s (blockSaved s) := by
  have grants (a : Access) (present : a ∈ dataEvents (wideEnter 640) s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 :=
    seedFrameSave_rights s entry.aligned entry.frame entry.write a (wideSave_dataEvents s ▸ present)
  exact segmentFromLoadedText s.pc [] blockSaveImage (image.drop 14) (wideEnter 640)
    (by simp [byteLength]) entry.even
    (by rw [List.nil_append]; exact (List.take_append_drop 14 image).symm ▸ entry.text.loaded)
    1536 entry.text.ram entry.text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grants a h).1) (fun a h => (grants a h).2)

end Crypto.Ed25519.PublicKey.RISCV64
