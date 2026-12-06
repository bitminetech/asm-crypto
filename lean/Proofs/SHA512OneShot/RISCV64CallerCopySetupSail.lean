import Proofs.SHA512OneShot.RISCV64CallerCompressorSail
import Proofs.SHA512OneShot.RISCV64UpdateBodySail

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace borrowedSegment_observed
  segmentFromLoadedText forwardEven)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.update

abbrev Invocation.blocks {base : Addr} (call : Invocation base) := messageBlocks call.message.bytes.data

abbrev Invocation.afterFullBlocks {base : Addr} (call : Invocation base) :=
  runUpdateBlocks call.blocks.length call.updateBlockSite

abbrev Invocation.copyEntry {base : Addr} (call : Invocation base) :=
  copySetup call.updateBlockSite call.blocks.length

set_option maxRecDepth 8192 in
theorem callerAfterFullBlocks_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.afterFullBlocks := by
  obtain ⟨_, front⟩ := callerUpdateBlockSite_trace call
  have rights := call.scoped.preserved front.permissions
  let placement : UpdateBlocksPlacement call.blocks.length call.updateBlockSite :=
    ⟨callerBlockGate call, callerBlockCall call, updateCompressorSail_fromCaller call⟩
  have operand := updateCompressor_fromCaller call
  obtain ⟨_, data, _, _⟩ := updateBlocks_sailTracePublic call.blocks call.blocks rfl placement placement rights rights
    ⟨rfl, fun _ _ => rfl⟩ operand operand (callerBlockCount call) (callerBlockCount call)
  exact ⟨_, front.append data⟩

set_option maxRecDepth 8192 in
theorem callerAfterFullBlocks_pc {base : Addr} (call : Invocation base) :
    call.afterFullBlocks.pc = base + 176#64 + 146#64 := by
  have input := updateFromCaller call
  have init := emptyUpdate_effect call.updateEntered _ input.abi.empty input.descriptor.count
  have pc := (descriptorMemory_fromCaller call).pc
  have after := runUpdateBlocks_control call.updateBlockSite call.blocks (callerBlockCount call)
    (updateCompressor_fromCaller call)
  rw [show call.afterFullBlocks.pc = _ from after.resume, show call.updateBlockSite.pc = _ from init.cursor, pc,
    BitVec.add_assoc, BitVec.add_assoc]
  rfl

private structure CopySetupTrace {base : Addr} (call : Invocation base) where
  events : List (List Crypto.RISCV64.Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events call.afterFullBlocks

set_option maxRecDepth 8192 in
noncomputable def callerCopySetupPlacement {base : Addr} (call : Invocation base) :
    SegmentAccess seedUpdateCopySetupImage seedUpdateCopySetup call.afterFullBlocks call.copyEntry := by
  have existsTrace : Nonempty (CopySetupTrace call) := by
    obtain ⟨events, path⟩ := callerAfterFullBlocks_trace call
    exact ⟨⟨events, path⟩⟩
  let trace := (Classical.choice existsTrace).path
  have code := (call.codeSlice image 176 208 (by decide) (by decide) (by decide +kernel) call.caller.code.updateCode).native trace
  have pc := callerAfterFullBlocks_pc call
  have even : call.afterFullBlocks.pc.toNat % 2 = 0 := by
    rw [pc]
    have aligned := call.caller.imageAligned
    exact forwardEven _ 146 (forwardEven _ 176 (by omega) (by decide)) (by decide)
  have split : image.take 51 ++ seedUpdateCopySetupImage ++ image.drop 53 = image := by decide +kernel
  exact segmentFromLoadedText (base + 176#64) (image.take 51) seedUpdateCopySetupImage (image.drop 53) seedUpdateCopySetup
    pc even (by rw [split]; exact code.loaded) 208 code.ram code.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

theorem callerCopySetup_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.copyEntry := by
  obtain ⟨_, first⟩ := callerAfterFullBlocks_trace call
  have last := borrowedSegment_observed (callerCopySetupPlacement call) (by decide +kernel) (by decide +kernel)
    copySetup_decode (call.scoped.preserved first.permissions)
  exact ⟨_, first.append last⟩

end Crypto.SHA512OneShot.RISCV64
