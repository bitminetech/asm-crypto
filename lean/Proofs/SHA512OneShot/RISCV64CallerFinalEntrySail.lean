import Proofs.SHA512OneShot.RISCV64CallerUpdateReturn
import Proofs.SHA512OneShot.RISCV64FinalFromCaller
import Proofs.Ed25519PublicKey.RISCV64SHAFinalDispatch

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.Poly1305.RISCV64 (execute callerEnter callerLeave savedBase aligned_add caller_enter_execution)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace segmentFromLoadedText forwardEven
  borrowedSegment_observed seedFrameSave_rights)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

private abbrev wrapperImage := Crypto.SHA512SeedImage.RISCV64.entry
private abbrev finalImage := Crypto.SHA512SeedImage.RISCV64.final

set_option maxRecDepth 8192 in
theorem callerUpdateDone_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es (wrapperUpdateOut call.view call.message) := by
  obtain ⟨_, prior⟩ := callerUpdateStatus_trace call
  let p := callerUpdateCallPlacement call
  have leave := borrowedSegment_observed p.leave (by decide +kernel) (by decide +kernel)
    seedUpdateTail_decode (call.scoped.preserved prior.permissions)
  exact ⟨_, prior.append leave⟩

set_option maxRecDepth 8192 in
private theorem updateDonePC {base : Addr} (call : Invocation base) :
    (wrapperUpdateOut call.view call.message).pc = base + 46#64 := by
  let s := call.view
  let update := seedWrapperUpdateEntry s
  have init := callerInit call
  have result := messageUpdate_reference update call.message (updateFromCaller call)
  have start := (seedWrapperInit_effect (seedWrapperEntered s)).1
  have ready := seedInitCall_result (seedWrapperInitEntry s) init
  have next := (seedWrapperUpdate_effect (seedWrapperInitReturn s)).1
  have entryPC : s.pc = base := call.caller.pc
  have pc : (seedWrapperEntered s).pc = s.pc + 28#64 := (caller_enter_execution s 208).2.1
  rw [show (wrapperUpdateOut s call.message).pc = _ from result.abi.returns,
    show update.reg 1#5 = _ from next.ra,
    show (seedWrapperInitReturn s).pc = _ from ready.returns,
    show (seedWrapperInitEntry s).reg 1#5 = _ from start.ra, pc, entryPC, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private structure WrapperToFinal {base : Addr} (call : Invocation base) where
  events : List (List Crypto.RISCV64.Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events (wrapperUpdateOut call.view call.message)

set_option maxRecDepth 8192 in
noncomputable def callerFinalArgsPlacement {base : Addr} (call : Invocation base) :
    SegmentAccess seedWrapperFinalImage seedWrapperFinal (wrapperUpdateOut call.view call.message) call.finalState := by
  have trace : Nonempty (WrapperToFinal call) := by
    obtain ⟨es, trace⟩ := callerUpdateDone_trace call
    exact ⟨⟨es, trace⟩⟩
  let path := (Classical.choice trace).path
  have load := call.codeSlice wrapperImage 0 88 (by decide) (by decide) (by decide +kernel)
    (by simpa using call.caller.code.entryCode)
  have code : CallerText wrapperImage base 88 (wrapperUpdateOut call.view call.message) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using load.native path
  have pc := updateDonePC call
  have even : (wrapperUpdateOut call.view call.message).pc.toNat % 2 = 0 := by
    rw [pc]
    have aligned := call.caller.imageAligned
    exact forwardEven _ 46 (by omega) (by decide)
  have split : wrapperImage.take 21 ++ seedWrapperFinalImage ++ wrapperImage.drop 24 = wrapperImage := by decide +kernel
  exact segmentFromLoadedText base (wrapperImage.take 21) seedWrapperFinalImage (wrapperImage.drop 24)
    seedWrapperFinal pc even (by rw [split]; exact code.loaded) 88 code.ram code.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

set_option maxRecDepth 8192 in
theorem callerFinalState_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.finalState := by
  obtain ⟨_, prior⟩ := callerUpdateDone_trace call
  have args := borrowedSegment_observed (callerFinalArgsPlacement call) (by decide +kernel) (by decide +kernel)
    seedWrapperFinalArgs_decode (call.scoped.preserved prior.permissions)
  exact ⟨_, prior.append args⟩

private theorem finalStatePC {base : Addr} (call : Invocation base) : call.finalState.pc = base + 384#64 := by
  have front := (seedWrapperFinal_effect (wrapperUpdateOut call.view call.message)).1.pc
  rw [show call.finalState.pc = _ from front, updateDonePC call, BitVec.add_assoc]
  rfl

private structure FinalStateTrace {base : Addr} (call : Invocation base) where
  events : List (List Crypto.RISCV64.Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events call.finalState

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def callerFinalizeSavePlacement {base : Addr} (call : Invocation base) :
    SegmentAccess seedFinalizeFrameImage (callerEnter 0) call.finalState call.finalEntered := by
  have trace : Nonempty (FinalStateTrace call) := by
    obtain ⟨events, located⟩ := callerFinalState_trace call
    exact ⟨⟨events, located⟩⟩
  let path := (Classical.choice trace).path
  let s := call.view
  let frame := call.memory.frame
  let slots := regionSlice frame 752 104
  have geom := finalEntryGeometry call
  have loc : savedBase call.finalState = frame.base + 752#64 := geom.saved
  have code := (call.codeSlice finalImage 384 310 (by decide) (by decide)
    (by decide +kernel) call.caller.code.finalCode).native path
  have pc := finalStatePC call
  have even : call.finalState.pc.toNat % 2 = 0 := by
    rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 384 (by omega) (by decide)
  have aligned : (savedBase call.finalState).toNat % 8 = 0 := by
    have h : (s.reg 2#5).toNat % 16 = 0 := call.caller.stackAligned
    rw [loc]
    have root : frame.base.toNat % 8 = 0 := by
      change (s.reg 2#5 - 1184#64).toNat % 8 = 0
      rw [BitVec.toNat_sub]
      change (2^64 - 1184 + (s.reg 2#5).toNat) % 2^64 % 8 = 0
      omega
    exact aligned_add _ _ root (by decide)
  have extent : 752 + 104 ≤ frame.bytes := by change 752 + 104 ≤ 1184; decide
  have valid := regionSlice_valid _ 752 104 call.caller.memory.frameValid extent
  have contained := regionSlice_inside _ 752 104 call.caller.memory.frameValid extent
  have ram : Crypto.RISCV64.SailPort.RAMWindow (savedBase call.finalState) 104 := by
    rw [loc]
    exact call.spanRAM slots valid (by change 0 < 104; decide) (fun p h => .inr (.inr (contained p h)))
  have write : call.finalState.mem.canWrite (savedBase call.finalState) 104 = true := by
    change call.finalState.mem.allPerm (fun p => p.w && !p.x) (savedBase call.finalState) 104 = true
    rw [allPerm_eq_of_perm path.permissions, loc]
    exact call.spanWrite slots valid (fun p h => .inr (contained p h))
  have split : seedFinalizeFrameImage ++ finalImage.drop 14 = finalImage := List.take_append_drop 14 _
  exact segmentFromLoadedText (base + 384#64) [] seedFinalizeFrameImage (finalImage.drop 14) (callerEnter 0)
    (by simpa [Crypto.Keccak256.byteLength] using pc) even (by rw [List.nil_append, split]; exact code.loaded) 310 code.ram code.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (seedFrameSave_rights _ aligned ram write a h).1)
    (fun a h => (seedFrameSave_rights _ aligned ram write a h).2)

theorem callerFinalEntered_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.finalEntered := by
  obtain ⟨_, prior⟩ := callerFinalState_trace call
  have save := borrowedSegment_observed (callerFinalizeSavePlacement call) (by decide +kernel) (by decide +kernel)
    seedFinalizeFrame_decode (call.scoped.preserved prior.permissions)
  exact ⟨_, prior.append save⟩

end Crypto.SHA512OneShot.RISCV64
