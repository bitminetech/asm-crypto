import Proofs.Ed25519ScalarReduce.ARMCallPairs
import Proofs.Ed25519ScalarReduce.ARMFragmentTrace

namespace Crypto.Ed25519.ScalarReduce.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (callerEnter reserveLocals emptyEvents addImm nextEvent run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append enteredState)
open Crypto.Ed25519.PublicKey.ARM64 (snapshotEvents)

private def framed (s : Arm64.State) := runDecoded (callerEnter 128) s

private theorem Invocation.framed_cursors {base : Addr} (call : Invocation base) :
    (framed call.cpu).pc = base + 32 ∧ (framed call.cpu).sp = (localsRegion call.cpu).base := by
  change (runDecoded (callerEnter 128) call.cpu).pc = _ ∧ (runDecoded (callerEnter 128) call.cpu).sp = _
  rw [call.capture_frame]
  constructor
  · change call.cpu.pc + 28#64 + 4#64 = _
    rw [call.entry, BitVec.add_assoc]
    rfl
  · change call.cpu.sp - 96#64 - 128#64 = call.cpu.sp - 224#64
    bv_omega

private theorem entry_trace_view {base : Addr} (call : Invocation base) :
    decodedEvents (callerEnter 128) call.cpu =
      Crypto.HMACSHA256.ARM64.frameEnterEvents base call.cpu.sp 96#64 ++
        [⟨base + 28#64, base + 32#64, call.cpu.sp - 96#64, call.cpu.sp - 224#64, []⟩] := by
  have aligned := Crypto.BlsG1Double.ARM64.aligned_sub call.cpu.sp 96#64
    (beq_iff_eq.mp call.alignedStack) (by decide +kernel)
  rw [caller_enter_events call.cpu call.alignedStack aligned call.saved_slot, call.entry]

private theorem setup_events (s : Arm64.State) :
    decodedEvents setup s =
      decodedEvents (callerEnter 128) s ++ decodedEvents capturePointers (framed s) ++
      decodedEvents (copyBlock 0) (beforeCopy s) ++ decodedEvents (copyBlock 32) (afterLow s) := by
  simp only [setup_shape, decodedEvents_append, run_append, framed, beforeCopy, afterLow]
  rfl

private theorem copy_low_trace {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    decodedEvents (copyBlock 0) (beforeCopy a.cpu) =
      decodedEvents (copyBlock 0) (beforeCopy b.cpu) := by
  have hA : decodedEvents (copyBlock 0) (beforeCopy a.cpu) =
      snapshotEvents _ _ _ _ := copy_events (beforeCopy a.cpu) 0 (a.first_snapshot_grants 0 (by decide))
  have hB : decodedEvents (copyBlock 0) (beforeCopy b.cpu) =
      snapshotEvents _ _ _ _ := copy_events (beforeCopy b.cpu) 0 (b.first_snapshot_grants 0 (by decide))
  obtain ⟨_, _, _, _, aSP, aPC, _, _⟩ := a.before_copy_pointer
  obtain ⟨_, _, _, _, bSP, bPC, _, _⟩ := b.before_copy_pointer
  rw [hA, hB, aSP, bSP, aPC, bPC, a.low_copy_cursors.1, a.low_copy_cursors.2,
    b.low_copy_cursors.1, b.low_copy_cursors.2]
  simp only [inputHalf, stackSlot, Crypto.HMACSHA256.regionSlice, inputRegion]
  rw [same.local_base, same.input]

private theorem copy_high_trace {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    decodedEvents (copyBlock 32) (afterLow a.cpu) =
      decodedEvents (copyBlock 32) (afterLow b.cpu) := by
  have hA : decodedEvents (copyBlock 32) (afterLow a.cpu) =
      snapshotEvents _ _ _ _ := copy_events (afterLow a.cpu) 32 a.second_snapshot_grants
  have hB : decodedEvents (copyBlock 32) (afterLow b.cpu) =
      snapshotEvents _ _ _ _ := copy_events (afterLow b.cpu) 32 b.second_snapshot_grants
  obtain ⟨_, _, _, _, aSP, aPC, _, _⟩ := a.before_copy_pointer
  obtain ⟨_, _, _, _, bSP, bPC, _, _⟩ := b.before_copy_pointer
  have aMove := copyBlock_effect (beforeCopy a.cpu) 0 (a.first_snapshot_grants 0 (by decide))
  have bMove := copyBlock_effect (beforeCopy b.cpu) 0 (b.first_snapshot_grants 0 (by decide))
  have sA : (afterLow a.cpu).sp = (localsRegion a.cpu).base := aMove.sp.trans aSP
  have sB : (afterLow b.cpu).sp = (localsRegion b.cpu).base := bMove.sp.trans bSP
  have pA : (afterLow a.cpu).pc = (base + 44) + 24 := aMove.pc.trans (congrArg (· + 24) aPC)
  have pB : (afterLow b.cpu).pc = (base + 44) + 24 := bMove.pc.trans (congrArg (· + 24) bPC)
  rw [hA, hB, sA, sB, pA, pB, a.high_copy_cursors.1, a.high_copy_cursors.2,
    b.high_copy_cursors.1, b.high_copy_cursors.2]
  simp only [inputHalf, stackSlot, Crypto.HMACSHA256.regionSlice, inputRegion]
  rw [same.local_base, same.input]

theorem setup_trace {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    decodedEvents setup a.cpu = decodedEvents setup b.cpu := by
  rw [setup_events, setup_events, entry_trace_view a, entry_trace_view b, same.stack,
    capture_events, capture_events, a.framed_cursors.1, b.framed_cursors.1,
    a.framed_cursors.2, b.framed_cursors.2, same.local_base,
    copy_low_trace a b same, copy_high_trace a b same]

theorem prefix_trace {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    decodedEvents (setup ++ mulLowerArgs) a.cpu =
      decodedEvents (setup ++ mulLowerArgs) b.cpu := by
  obtain ⟨_, _, aSP, aPC, _⟩ := a.snapshot_state
  obtain ⟨_, _, bSP, bPC, _⟩ := b.snapshot_state
  rw [decodedEvents_append, decodedEvents_append, setup_trace a b same, setup_effect, setup_effect,
    (argument_events _).1, (argument_events _).1, aSP, bSP, aPC, bPC, same.local_base]

theorem upper_arguments_trace {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    decodedEvents mulUpperArgs (afterFirstMultiply a.cpu) =
      decodedEvents mulUpperArgs (afterFirstMultiply b.cpu) := by
  obtain ⟨_, _, _, _, _, _, aPC, _, aSP⟩ := a.first_native_call
  obtain ⟨_, _, _, _, _, _, bPC, _, bSP⟩ := b.first_native_call
  rw [(argument_events _).2.1, (argument_events _).2.1, aPC, bPC, aSP, bSP, same.local_base]

theorem addition_arguments_trace {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    decodedEvents addArgs (afterUpperMultiply a.cpu) =
      decodedEvents addArgs (afterUpperMultiply b.cpu) := by
  obtain ⟨_, _, _, _, _, _, _, aPC, _, aSP⟩ := a.upper_native_call
  obtain ⟨_, _, _, _, _, _, _, bPC, _, bSP⟩ := b.upper_native_call
  rw [(argument_events _).2.2, (argument_events _).2.2, aPC, bPC, aSP, bSP, same.local_base]

end Crypto.Ed25519.ScalarReduce.ARM64
