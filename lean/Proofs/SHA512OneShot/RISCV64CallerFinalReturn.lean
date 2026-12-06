import Proofs.SHA512OneShot.RISCV64CallerDigestSail
import Proofs.SHA512OneShot.RISCV64WrapperSail
import Proofs.Ed25519PublicKey.RISCV64SHAFinalReturnAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.Poly1305.RISCV64 (execute callerLeave aligned_add)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock)
open Crypto.Ed25519.PublicKey.RISCV64 (SHAFinalReturnMemory seedSHAFinalReturn_fromMemory
  BorrowedSailTrace segmentFromLoadedText forwardEven borrowedSegment_observed)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (logical_read_one)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

abbrev Invocation.finalBodyOut {base : Addr} (call : Invocation base) := finalBody call.finalEntered call.tail
abbrev Invocation.finalStatus {base : Addr} (call : Invocation base) := execute seedFinalizeStatus call.finalBodyOut

noncomputable def callerFullFinalBody {base : Addr} (call : Invocation base) :
    FinalBodyPlacement call.finalEntered call.countWord := by
  refine ⟨callerPaddingPlacement call, ?_, ?_⟩
  · rw [callerTailSize call]
    exact callerPrepareLength call
  · rw [callerTailSize call]
    exact callerFinalDigestPlacement call

set_option maxRecDepth 8192 in
theorem callerFinalBody_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.finalBodyOut := by
  obtain ⟨_, prior⟩ := callerFinalEntered_trace call
  have rights := call.scoped.preserved prior.permissions
  have ready := (wrapperFromCaller call).final
  let placement := callerFullFinalBody call
  let first := firstPadBlock call.message.bytes.data
  let last := lastPadBlock call.message.bytes.data
  obtain ⟨_, done, _, _, _⟩ := finalBody_sailTracePublic call.countWord first first last last placement placement
    ready ready rights rights ⟨rfl, fun _ _ => rfl⟩
  rw [callerTailSize call] at done
  exact ⟨_, prior.append done⟩

set_option maxRecDepth 8192 in
theorem callerFinalBodyPCStack {base : Addr} (call : Invocation base) :
    call.finalBodyOut.pc = base + 384#64 + 276#64 ∧ call.finalBodyOut.reg 2#5 = call.floor + 752#64 := by
  have r := finalBody_result call.finalEntered call.countWord _ _ (wrapperFromCaller call).final
  rw [callerTailSize call] at r
  have f := finalEntryGeometry call
  refine ⟨?_, r.stack.trans f.sp⟩
  rw [show call.finalBodyOut.pc = _ from r.cursor, f.pc]
  simp only [BitVec.add_assoc]
  rfl

private structure FinalBodyTrace {base : Addr} (call : Invocation base) where
  events : List (List Crypto.RISCV64.Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events call.finalBodyOut

set_option maxRecDepth 8192 in
noncomputable def callerFinalStatusPlacement {base : Addr} (call : Invocation base) :
    SegmentAccess seedFinalizeStatusImage seedFinalizeStatus call.finalBodyOut call.finalStatus := by
  have result : Nonempty (FinalBodyTrace call) := by
    obtain ⟨es, trace⟩ := callerFinalBody_trace call
    exact ⟨⟨es, trace⟩⟩
  let path := (Classical.choice result).path
  have text := (call.codeSlice image 384 310 (by decide) (by decide) (by decide +kernel) call.caller.code.finalCode).native path
  have pc := (callerFinalBodyPCStack call).1
  have even : call.finalBodyOut.pc.toNat % 2 = 0 := by
    rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 276 (forwardEven _ 384 (by omega) (by decide)) (by decide)
  have split : image.take 90 ++ seedFinalizeStatusImage ++ image.drop 91 = image := by decide +kernel
  exact segmentFromLoadedText (base + 384#64) (image.take 90) seedFinalizeStatusImage (image.drop 91)
    seedFinalizeStatus pc even (by rw [split]; exact text.loaded) 310 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

theorem callerFinalStatus_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.finalStatus := by
  obtain ⟨_, prior⟩ := callerFinalBody_trace call
  have status := borrowedSegment_observed (callerFinalStatusPlacement call) (by decide +kernel) (by decide +kernel)
    seedFinalizeStatus_decode (call.scoped.preserved prior.permissions)
  exact ⟨_, prior.append status⟩

theorem callerFrameAligned {base : Addr} (call : Invocation base) : call.floor.toNat % 8 = 0 := by
  have h : (call.view.reg 2#5).toNat % 16 = 0 := call.caller.stackAligned
  change (call.view.reg 2#5 - 1184#64).toNat % 8 = 0
  rw [BitVec.toNat_sub]
  change (2^64 - 1184 + (call.view.reg 2#5).toNat) % 2^64 % 8 = 0
  omega

theorem callerFrameRAM {base : Addr} (call : Invocation base) : RAMWindow call.floor 1184 :=
  call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))

theorem callerFrameReadable {base : Addr} (call : Invocation base) {s : CPU} {events}
    (trace : BorrowedSailTrace call.memory.scope.protected call.view events s) (off : Nat) (fit : off < 1184) :
    s.mem.canRead (call.floor + BitVec.ofNat 64 off) 1 = true :=
  trace.keepsRead _ 1 (logical_read_one call.caller.memory (.inr (.inr (.inl
    (caller_region_contains_offset _ call.caller.memory.frameValid off fit)))))

set_option maxRecDepth 8192 in
theorem callerFinalReturnMemory {base : Addr} (call : Invocation base) :
    SHAFinalReturnMemory (base + 384#64) call.finalStatus := by
  have body :=  callerFinalBodyPCStack call
  have status := seedFinalizeStatus_effect call.finalBodyOut
  have pc : call.finalStatus.pc = base + 384#64 + 278#64 := by
    rw [show call.finalStatus.pc = _ from status.2.2.2, body.1, BitVec.add_assoc]
    rfl
  have stack : call.finalStatus.reg 2#5 = call.floor + 752#64 := status.2.1.trans body.2
  obtain ⟨_, trace⟩ := callerFinalStatus_trace call
  have code := (call.codeSlice image 384 310 (by decide) (by decide) (by decide +kernel) call.caller.code.finalCode).native trace
  refine ⟨code, pc, ?_, ?_, ?_, ?_⟩
  · rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 278 (forwardEven _ 384 (by omega) (by decide)) (by decide)
  · rw [stack]
    exact aligned_add _ _ (callerFrameAligned call) (by decide)
  · rw [stack]
    exact (callerFrameRAM call).offset (k := 752) (size := 104) (by decide) (by decide)
  · intro j fit
    rw [stack, BitVec.add_assoc, ← show BitVec.ofNat 64 752 = 752#64 from rfl, ← BitVec.ofNat_add]
    exact callerFrameReadable call trace _ (by omega)

noncomputable def callerFinalizePlacement {base : Addr} (call : Invocation base) :
    FinalizeCallPlacement call.finalState call.countWord :=
  ⟨callerFinalizeSavePlacement call, callerFullFinalBody call,
    (callerTailSize call).symm ▸ callerFinalStatusPlacement call,
    (callerTailSize call).symm ▸ seedSHAFinalReturn_fromMemory (callerFinalReturnMemory call)⟩

theorem callerFinalizeDone_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es (wrapperFinalOut call.view call.message) := by
  obtain ⟨_, prior⟩ := callerFinalStatus_trace call
  have last := borrowedSegment_observed (seedSHAFinalReturn_fromMemory (callerFinalReturnMemory call))
    (by decide +kernel) (by decide +kernel) seedFinalizeLeave_decode (call.scoped.preserved prior.permissions)
  exact ⟨_, prior.append last⟩

end Crypto.SHA512OneShot.RISCV64
