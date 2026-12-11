import Proofs.Ed25519PointEncode.ARM64Return

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay releaseLocals release_locals addImm checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameReturnEvents restore_code_events)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)

theorem returnTraceShape {base : Word} {c : Invocation base} {s : State}
    (tail : EncoderTail c s 112) :
    let st := encodedPointStored s
    let restored := releaseLocals st 96#12
    decodedEvents epilogue st =
      instructionObservation (addImm .sp .sp 96#12) st ::
        frameReturnEvents restored.pc restored.sp 96#64 (restored.mem.read64 (restored.sp + 8#64)) := by
  let st := encodedPointStored s
  let restored := releaseLocals st 96#12
  have aligned : restored.spAligned = true := (returnGrants tail).1
  have reads : ∀ i : Fin 12, restored.mem.canRead
      (restored.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := (returnGrants tail).2
  change instructionObservation (addImm .sp .sp 96#12) st ::
    decodedEvents (Crypto.HMACSHA256.ARM64.restoreCode 96#64)
      (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 96#12) st) = _
  rw [release_locals]
  exact congrArg (List.cons _) (restore_code_events restored 96#64 aligned reads)

private theorem returnFetch (pc sp link : Word) (ev : InstructionObservation)
    (found : ev ∈ frameReturnEvents pc sp 96#64 link) :
    ∃ slot : Nat, slot + 4 ≤ 28 ∧ ev.pc = pc + BitVec.ofNat 64 slot := by
  obtain ⟨i, small, rfl⟩ := List.mem_iff_getElem.mp found
  change i < 7 at small
  interval_cases i
  · exact ⟨0, by decide, by change pc = pc + 0#64; simp⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨8, by decide, by change (pc + 4#64) + 4#64 = pc + 8#64; bv_omega⟩
  · exact ⟨12, by decide, by change ((pc + 4#64) + 4#64) + 4#64 = pc + 12#64; bv_omega⟩
  · exact ⟨16, by decide, by change (((pc + 4#64) + 4#64) + 4#64) + 4#64 = pc + 16#64; bv_omega⟩
  · exact ⟨20, by decide, rfl⟩
  · exact ⟨24, by decide, rfl⟩

private theorem returnData (pc sp link : Word) (ev : InstructionObservation)
    (found : ev ∈ frameReturnEvents pc sp 96#64 link) (a : DataAccess) (used : a ∈ ev.accesses) :
    ∃ slot : Nat, slot + a.bytes ≤ 96 ∧ a.address = sp + BitVec.ofNat 64 slot ∧ a.write = false := by
  obtain ⟨i, small, rfl⟩ := List.mem_iff_getElem.mp found
  change i < 7 at small
  interval_cases i
  · change a ∈ [⟨false, sp + 80#64, 8⟩, ⟨false, sp + 80#64 + 8#64, 8⟩] at used
    rcases List.mem_cons.mp used with rfl | next
    · exact ⟨80, (by decide : 80 + 8 ≤ 96), rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp next
      exact ⟨88, (by decide : 88 + 8 ≤ 96), by bv_omega, rfl⟩
  · change a ∈ [⟨false, sp + 64#64, 8⟩, ⟨false, sp + 64#64 + 8#64, 8⟩] at used
    rcases List.mem_cons.mp used with rfl | next
    · exact ⟨64, (by decide : 64 + 8 ≤ 96), rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp next
      exact ⟨72, (by decide : 72 + 8 ≤ 96), by bv_omega, rfl⟩
  · change a ∈ [⟨false, sp + 48#64, 8⟩, ⟨false, sp + 48#64 + 8#64, 8⟩] at used
    rcases List.mem_cons.mp used with rfl | next
    · exact ⟨48, (by decide : 48 + 8 ≤ 96), rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp next
      exact ⟨56, (by decide : 56 + 8 ≤ 96), by bv_omega, rfl⟩
  · change a ∈ [⟨false, sp + 32#64, 8⟩, ⟨false, sp + 32#64 + 8#64, 8⟩] at used
    rcases List.mem_cons.mp used with rfl | next
    · exact ⟨32, (by decide : 32 + 8 ≤ 96), rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp next
      exact ⟨40, (by decide : 40 + 8 ≤ 96), by bv_omega, rfl⟩
  · change a ∈ [⟨false, sp + 16#64, 8⟩, ⟨false, sp + 16#64 + 8#64, 8⟩] at used
    rcases List.mem_cons.mp used with rfl | next
    · exact ⟨16, (by decide : 16 + 8 ≤ 96), rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp next
      exact ⟨24, (by decide : 24 + 8 ≤ 96), by bv_omega, rfl⟩
  · change a ∈ [⟨false, sp, 8⟩, ⟨false, sp + 8#64, 8⟩] at used
    rcases List.mem_cons.mp used with rfl | next
    · exact ⟨0, (by decide : 0 + 8 ≤ 96), by simp, rfl⟩
    · obtain rfl := List.mem_singleton.mp next
      exact ⟨8, (by decide : 8 + 8 ≤ 96), rfl, rfl⟩
  · exact False.elim (List.not_mem_nil used)

theorem returnOwns {base : Word} {c : Invocation base} {s : State} (tail : EncoderTail c s 112)
    {seen : List InstructionObservation}
    (path : Replay (image base) (encodedPointStored s) epilogue seen (returnedFromStore s)) :
    ∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  rw [path.decoded_events, returnTraceShape tail]
  let st := encodedPointStored s
  let restored := releaseLocals st 96#12
  have finish := encodeFinish_effect s (storeGrants tail)
  have pc : st.pc = base + BitVec.ofNat 64 136 := by
    rw [show st.pc = s.pc + 24#64 from finish.pc, tail.pc, BitVec.add_assoc]
    rfl
  have restoredPC : restored.pc = base + BitVec.ofNat 64 140 := by
    change st.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have restoredSP : restored.sp = (saveRegion c.cpu).base := by
    change st.sp + 96#64 = _
    rw [show st.sp = s.sp from finish.stack, tail.stack, saveAreaBase]
    bv_omega
  intro ev found
  rcases List.mem_cons.mp found with rfl | body
  · exact pureObserved c _ _ 136 pc (by decide) rfl
  · obtain ⟨slot, bound, fetch⟩ := returnFetch restored.pc restored.sp _ ev body
    refine ⟨?_, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
    · rintro p (⟨i, narrow, rfl⟩ | ⟨a, used, _, i, narrow, rfl⟩)
      · rw [fetch, restoredPC, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact .inl (.inl (caller_region_contains_offset _ c.encoderFits _
          (by change 140 + (slot + i) < 168; omega)))
      · obtain ⟨atSlot, inside, addr, _⟩ := returnData restored.pc restored.sp _ ev body a used
        rw [addr, restoredSP, BitVec.add_assoc, ← BitVec.ofNat_add]
        have saved := caller_region_contains_offset (saveRegion c.cpu) (saveAreaValid c) (atSlot + i)
          (by change atSlot + i < 96; omega)
        exact .inr (.inl (slice_inside c.stackValid (by decide : 352 + 96 ≤ 448) (by decide) _ saved))
    · rintro _ ⟨a, used, write, _, _, _⟩
      obtain ⟨_, _, _, read⟩ := returnData restored.pc restored.sp _ ev body a used
      simp [read] at write

set_option maxRecDepth 12000 in
theorem returnRoutine {base : Word} {c : Invocation base} {s : State} (tail : EncoderTail c s 112)
    (tick : Nat) :
    ∃ seen, NativePath base (stationary (borrow base c.cpu)) tick (encodedPointStored s) seen (returnedFromStore s) ∧
      seen.length = 8 ∧ seen = decodedEvents epilogue (encodedPointStored s) ∧ ∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  obtain ⟨seen, path, bound⟩ := returnReplay tail
  have straight := checkStraightLine_permitted decodes.2.2.2.2.2.2.2.2.2.2.2.2
  have native := Crypto.ARM64.Linked.replay_linked (imageAt := fun _ : Unit => image base) (routine := ()) path straight
  exact ⟨seen, NativePath.fromSerial (fun _ => Executable.wrapper) native (returnOwns tail path) tick, bound, path.decoded_events, returnOwns tail path⟩

end Crypto.Ed25519.PointEncode.ARM64
