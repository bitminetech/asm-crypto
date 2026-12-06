import Proofs.SHA512OneShot.RISCV64CallerCopyAdmission
import Proofs.SHA512OneShot.RISCV64CallFrameSail
import Proofs.Ed25519PublicKey.RISCV64SHAUpdateReturnAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.Poly1305.RISCV64 (execute callerLeave savedBase aligned_add)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace segmentFromLoadedText forwardEven
  borrowedSegment_observed SHAUpdateReturnMemory seedUpdateReturn_fromMemory)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (logical_read_one)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.update

abbrev Invocation.afterCopy {base : Addr} (call : Invocation base) := enteredBody call.updateEntered call.message

abbrev Invocation.afterStatus {base : Addr} (call : Invocation base) := execute seedFinalizeStatus call.afterCopy

set_option maxRecDepth 8192 in
theorem callerCopyDone_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.afterCopy := by
  obtain ⟨_, prefixTrace⟩ := callerCopySetup_trace call
  have ready := call.scoped.preserved prefixTrace.permissions
  let place := callerTailCopyPlacement call
  obtain ⟨_, copy, _, _⟩ := tailCopy_sailTracePublic call.tail place place ready ready ⟨rfl, fun _ _ => rfl⟩
  exact ⟨_, prefixTrace.append copy⟩

set_option maxRecDepth 8192 in
private theorem copyExitGeometry {base : Addr} (call : Invocation base) :
    call.afterCopy.pc = base + 176#64 + 174#64 ∧
      call.afterCopy.reg 2#5 = call.memory.frame.base + 752#64 := by
  let data := call.updateBlockSite
  let opened := call.updateEntered
  let s := call.view
  have input := updateFromCaller call
  have prefixView := emptyUpdate_effect opened _ input.abi.empty input.descriptor.count
  have result := updateData_effect data call.blocks (callerBlockCount call) (updateCompressor_fromCaller call)
    input.abi.copyApart
  have tail : (data.reg 18#5).toNat % 128 = call.tail := by
    rw [show data.reg 18#5 = _ from prefixView.bytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.caller.memory.countFits]
  rw [tail] at result
  have entry := wrapperUpdateEntry_view s (callerInit call)
  have atFrame : seedWrapperContext s - 112#64 = call.memory.frame.base + 752#64 := by
    change s.reg 2#5 - 320#64 - 112#64 = s.reg 2#5 - 1184#64 + 752#64
    rw [BitVec.sub_sub, show 320#64 + 112#64 = 432#64 from rfl, show 1184#64 = 432#64 + 752#64 from rfl,
      ← BitVec.sub_sub, BitVec.sub_add_cancel]
  refine ⟨?_, result.stack.trans (prefixView.stack.trans (entry.sp.trans atFrame))⟩
  rw [show call.afterCopy.pc = _ from result.cursor, show data.pc = _ from prefixView.cursor,
    show opened.pc = _ from (descriptorMemory_fromCaller call).pc]
  simp only [BitVec.add_assoc]
  rfl

private structure CopyTrace {base : Addr} (call : Invocation base) where
  events : List (List Crypto.RISCV64.Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events call.afterCopy

set_option maxRecDepth 8192 in
noncomputable def callerUpdateStatusPlacement {base : Addr} (call : Invocation base) :
    SegmentAccess seedUpdateStatusImage seedFinalizeStatus call.afterCopy call.afterStatus := by
  have result : Nonempty (CopyTrace call) := by
    obtain ⟨es, trace⟩ := callerCopyDone_trace call
    exact ⟨⟨es, trace⟩⟩
  let trace := (Classical.choice result).path
  have text := (call.codeSlice image 176 208 (by decide) (by decide) (by decide +kernel) call.caller.code.updateCode).native trace
  have pc := (copyExitGeometry call).1
  have even : call.afterCopy.pc.toNat % 2 = 0 := by
    have aligned := call.caller.imageAligned
    rw [pc]
    exact forwardEven _ 174 (forwardEven _ 176 (by omega) (by decide)) (by decide)
  have split : image.take 60 ++ seedUpdateStatusImage ++ image.drop 61 = image := by decide +kernel
  exact segmentFromLoadedText (base + 176#64) (image.take 60) seedUpdateStatusImage (image.drop 61)
    seedFinalizeStatus pc even (by rw [split]; exact text.loaded) 208 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

theorem callerUpdateStatus_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.afterStatus := by
  obtain ⟨_, first⟩ := callerCopyDone_trace call
  have status := borrowedSegment_observed (callerUpdateStatusPlacement call) (by decide +kernel)
    (by decide +kernel) seedUpdateStatus_decode (call.scoped.preserved first.permissions)
  exact ⟨_, first.append status⟩

set_option maxRecDepth 8192 in
theorem callerUpdateReturnMemory {base : Addr} (call : Invocation base) :
    SHAUpdateReturnMemory (base + 176#64) call.afterStatus := by
  let s := call.view
  let root := call.memory.frame.base
  have front := copyExitGeometry call
  have status := seedFinalizeStatus_effect call.afterCopy
  have pc : call.afterStatus.pc = base + 176#64 + 176#64 := by
    rw [show call.afterStatus.pc = _ from status.2.2.2, front.1, BitVec.add_assoc]
    rfl
  have sp : call.afterStatus.reg 2#5 = root + 752#64 := status.2.1.trans front.2
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  have frameEven : root.toNat % 8 = 0 := by
    have aligned : (s.reg 2#5).toNat % 16 = 0 := call.caller.stackAligned
    change (s.reg 2#5 - 1184#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    change (2^64 - 1184 + (s.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  obtain ⟨_, trace⟩ := callerUpdateStatus_trace call
  have code := (call.codeSlice image 176 208 (by decide) (by decide) (by decide +kernel) call.caller.code.updateCode).native trace
  refine ⟨code, pc, ?_, ?_, ?_, ?_⟩
  · rw [pc]
    have aligned := call.caller.imageAligned
    exact forwardEven _ 176 (forwardEven _ 176 (by omega) (by decide)) (by decide)
  · rw [sp]
    exact aligned_add _ _ frameEven (by decide)
  · rw [sp]
    exact frameRAM.offset (k := 752) (size := 104) (by change 752 + 104 ≤ 1184; decide) (by decide)
  · intro j fit
    rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 752 = 752#64 from rfl, ← BitVec.ofNat_add]
    exact trace.keepsRead _ 1 (logical_read_one call.caller.memory (.inr (.inr (.inl
      (caller_region_contains_offset _ call.caller.memory.frameValid _ (by change 752 + j < 1184; omega))))))

noncomputable def callerUpdateCallPlacement {base : Addr} (call : Invocation base) :
    UpdateCallPlacement (seedWrapperUpdateEntry call.view) call.message :=
  ⟨updateSaveSail_fromCaller call,
    ⟨descriptorSail_fromCaller call, ⟨callerBlockGate call, callerBlockCall call, updateCompressorSail_fromCaller call⟩,
      callerCopySetupPlacement call, callerTailCopyPlacement call⟩,
    callerUpdateStatusPlacement call, seedUpdateReturn_fromMemory (callerUpdateReturnMemory call)⟩

end Crypto.SHA512OneShot.RISCV64
