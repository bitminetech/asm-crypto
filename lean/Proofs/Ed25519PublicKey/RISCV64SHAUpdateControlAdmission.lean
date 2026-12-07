import Proofs.Ed25519PublicKey.RISCV64CallerSHAUpdateDescriptor

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Keccak256 (byteLength)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.update

structure SHAUpdateCopyFront (base : Addr) (s : CPU) where
  descriptor : SegmentAccess seedUpdateInitialImage seedUpdateInitial s (seedUpdateBeforeBlocks s)
  check : SegmentAccess seedUpdateCheckBlocksImage seedUpdateCheckBlocks (seedUpdateBeforeBlocks s)
    (seedUpdateBeforeCopySetup s)
  setup : SegmentAccess seedUpdateCopySetupImage seedUpdateCopySetup (seedUpdateBeforeCopySetup s)
    (seedUpdateBeforeCopy s)
  text : CallerText image base 208 (seedUpdateBeforeCopy s)
  view : SeedUpdatePrefixView s (seedUpdateBeforeCopy s)



set_option maxRecDepth 8192 in
theorem seedUpdateCopyFront_fromMemory {base : Addr} {s : CPU} (entry : SHAUpdateDescriptorMemory base s)
    (input : SeedUpdateInput s) : SHAUpdateCopyFront base s := by
  let check := seedUpdateBeforeBlocks s
  let setup := seedUpdateBeforeCopySetup s
  have first := seedUpdateDescriptor_fromMemory entry
  have after := entry.text.segment first (by decide +kernel) rfl
  have initial := initial_view s input.noBytes input.length
  have checkPC : check.pc = base + 126#64 := by
    rw [show check.pc = _ from initial.2.2.2.2.1, entry.pc, BitVec.add_assoc]
    rfl
  have checkEven : check.pc.toNat % 2 = 0 := by
    rw [show check.pc = _ from initial.2.2.2.2.1]
    exact forwardEven s.pc 98 entry.even (by decide)
  have checkSplit : image.take 44 ++ seedUpdateCheckBlocksImage ++ image.drop 46 = image := by decide +kernel
  have checkAccess : SegmentAccess seedUpdateCheckBlocksImage seedUpdateCheckBlocks check setup :=
    segmentFromLoadedText base (image.take 44) seedUpdateCheckBlocksImage (image.drop 46) seedUpdateCheckBlocks
      checkPC checkEven (by rw [checkSplit]; exact after.loaded) 208 after.ram after.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have blocks := noBlock_view check initial.1
  have setupPC : setup.pc = base + 146#64 := by
    rw [show setup.pc = _ from blocks.2.2.2.2.1, checkPC, BitVec.add_assoc]
    rfl
  have setupEven : setup.pc.toNat % 2 = 0 := by
    rw [show setup.pc = _ from blocks.2.2.2.2.1]
    exact forwardEven check.pc 20 checkEven (by decide)
  have setupSplit : image.take 51 ++ seedUpdateCopySetupImage ++ image.drop 53 = image := by decide +kernel
  have before := after.segment checkAccess (by decide +kernel) rfl
  have setupAccess : SegmentAccess seedUpdateCopySetupImage seedUpdateCopySetup setup (seedUpdateBeforeCopy s) :=
    segmentFromLoadedText base (image.take 51) seedUpdateCopySetupImage (image.drop 53) seedUpdateCopySetup
      setupPC setupEven (by rw [setupSplit]; exact before.loaded) 208 before.ram before.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  exact ⟨first, checkAccess, setupAccess, before.segment setupAccess (by decide +kernel) rfl,
    seedUpdateBeforeCopy_result s input.noBytes input.length⟩

end Crypto.Ed25519.PublicKey.RISCV64
