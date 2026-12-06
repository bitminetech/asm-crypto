import Proofs.Ed25519ScalarReduce.ARMWrapperTrace

namespace Crypto.Ed25519.ScalarReduce.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (nextEvent addImm releaseLocals release_locals)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restoreCode frameReturnEvents restore_code_events)
open Crypto.Kzg.FrMul.ARM64 (clear)

private def literalEvents (pc sp : Addr) : List InstructionObservation :=
  [nextEvent pc sp, nextEvent (pc + 4) sp, nextEvent (pc + 8) sp,
   nextEvent (pc + 12) sp [⟨true, sp + 32, 8⟩, ⟨true, sp + 40, 8⟩],
   nextEvent (pc + 16) sp [⟨true, sp + 48, 8⟩, ⟨true, sp + 56, 8⟩],
   nextEvent (pc + 20) sp, nextEvent (pc + 24) sp,
   nextEvent (pc + 28) sp, nextEvent (pc + 32) sp]

private theorem literal_events (s : Arm64.State)
    (w0 : s.mem.canWrite (s.sp + 32#64) 8 = true)
    (w1 : s.mem.canWrite (s.sp + 40#64) 8 = true)
    (w2 : s.mem.canWrite (s.sp + 48#64) 8 = true)
    (w3 : s.mem.canWrite (s.sp + 56#64) 8 = true) :
    decodedEvents finalArgs s = literalEvents s.pc s.sp := by
  simp (config := {decide := true}) [finalArgs, literalEvents, nextEvent,
    decodedEvents, instructionObservation, dataAccesses, addImm, Crypto.BlsFp12Conjugate.ARM64.move,
    Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64, addWithCarry64_add, BitVec.add_assoc,
    Arm64.execStp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.State.setMem, Arm64.Memory.writeSized, w0, w1, w2, w3,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.State.advancePC]

private theorem Invocation.literal_view {base : Addr} (call : Invocation base) :
    decodedEvents finalArgs (afterAddition call.cpu) = literalEvents (base + 152) (localsRegion call.cpu).base := by
  obtain ⟨_, _, _, pc, _, stack⟩ := call.addition_native_call
  let s := afterAddition call.cpu
  let loc := (localsRegion call.cpu).base
  have write (off : Nat) (fits : off + 8 ≤ 224) :
      s.mem.canWrite (s.sp + BitVec.ofNat 64 off) 8 = true := by
    rw [show s.sp = loc from stack]
    exact call.after_addition_grants.write _ _ (call.stack_access off 8 fits).2
  exact (literal_events s (write 32 (by decide)) (write 40 (by decide))
    (write 48 (by decide)) (write 56 (by decide))).trans (congrArg₂ literalEvents pc stack)

theorem final_arguments_trace {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    decodedEvents finalArgs (afterAddition a.cpu) = decodedEvents finalArgs (afterAddition b.cpu) := by
  rw [a.literal_view, b.literal_view, same.local_base]

private theorem release_prefix (s : Arm64.State) :
    decodedEvents [clear .x0, addImm .sp .sp 128] s =
      [nextEvent s.pc s.sp, ⟨s.pc + 4, s.pc + 8, s.sp, s.sp + 128, []⟩] ∧
    runDecoded [clear .x0, addImm .sp .sp 128] s = releaseLocals (cleared s) 128 := by
  constructor
  · simp (config := {decide := true}) [decodedEvents, clear, nextEvent, instructionObservation,
      dataAccesses, addImm, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.State.readReg,
      Arm64.State.writeReg, addWithCarry64_add, BitVec.add_assoc]
  · exact release_locals (cleared s) 128

private def suffixEvents (pc oldSP frameSP link : Addr) : List InstructionObservation :=
  [nextEvent pc oldSP, ⟨pc + 4, pc + 8, oldSP, frameSP, []⟩] ++
    frameReturnEvents (pc + 8) frameSP 96 link

set_option maxHeartbeats 1000000 in
private theorem release_trace {s : Arm64.State}
    (aligned : (releaseLocals (cleared s) 128).spAligned = true)
    (ready : ∀ i : Fin 12, (releaseLocals (cleared s) 128).mem.canRead
       ((releaseLocals (cleared s) 128).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents release s =
      suffixEvents s.pc s.sp (s.sp + 128) ((releaseLocals (cleared s) 128).mem.read64 (s.sp + 128#64 + 8#64)) := by
  change decodedEvents ([clear .x0, addImm .sp .sp 128] ++ restoreCode 96) s = _
  rw [decodedEvents_append, (release_prefix s).1, (release_prefix s).2, restore_code_events _ _ aligned ready]
  have cursor : (releaseLocals (cleared s) 128).pc = s.pc + 8 := by
    change s.pc + 4#64 + 4#64 = s.pc + 8#64
    bv_omega
  have stack : (releaseLocals (cleared s) 128).sp = s.sp + 128 := rfl
  simp only [suffixEvents, cursor, stack]; rfl

private theorem suffix_at (s : Arm64.State) (entry stack frame link : Addr)
    (pc : s.pc = entry) (sp : s.sp = stack) (frameSP : s.sp + 128#64 = frame)
    (saved : (releaseLocals (cleared s) 128).mem.read64 (frame + 8#64) = link)
    (aligned : (releaseLocals (cleared s) 128).spAligned = true)
    (ready : ∀ i : Fin 12, (releaseLocals (cleared s) 128).mem.canRead
      ((releaseLocals (cleared s) 128).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents release s = suffixEvents entry stack frame link := by
  have known := release_trace (s := s) aligned ready
  change decodedEvents release s =
    suffixEvents s.pc s.sp (s.sp + 128#64)
      ((releaseLocals (cleared s) 128).mem.read64 (s.sp + 128#64 + 8#64)) at known
  rwa [pc, sp, show stack + 128#64 = frame from (congrArg (· + 128#64) sp).symm.trans frameSP, saved] at known

private theorem release_alignment (s : Arm64.State) :
    (releaseLocals (cleared s) 128).spAligned = (((s.sp + 128#64) &&& 15#64) == 0#64) := rfl

private theorem release_readable (s : Arm64.State) (off : Addr) :
    let frame := releaseLocals (cleared s) 128
    frame.mem.canRead (frame.sp + off) 8 = s.mem.canRead (s.sp + 128#64 + off) 8 := rfl

private theorem release_word (s : Arm64.State) (addr : Addr) :
    (releaseLocals (cleared s) 128).mem.read64 addr = s.mem.read64 addr := rfl

attribute [local irreducible] afterFinalMultiply afterAddition afterUpperMultiply afterFirstMultiply
  afterSnapshots finalMultiply

private theorem Invocation.suffix_stack {base : Addr} (call : Invocation base) :
    (afterFinalMultiply call.cpu).sp + 128#64 = call.cpu.sp - 96#64 :=
  (congrArg (· + 128#64) (clear_effect (afterFinalMultiply call.cpu)).1.symm).trans call.restore_frame_sp

private theorem Invocation.suffix_aligned {base : Addr} (call : Invocation base) :
    (releaseLocals (cleared (afterFinalMultiply call.cpu)) 128).spAligned = true := by
  refine (release_alignment (afterFinalMultiply call.cpu)).trans ?_
  exact (congrArg (fun p : Addr => (p &&& 15#64) == 0#64) call.suffix_stack).trans
    (beq_iff_eq.mpr (Crypto.BlsG1Double.ARM64.aligned_sub call.cpu.sp 96#64
      (beq_iff_eq.mp call.alignedStack) (by decide +kernel)))

private theorem Invocation.suffix_ready {base : Addr} (call : Invocation base) (i : Fin 12) :
    let frame := releaseLocals (cleared (afterFinalMultiply call.cpu)) 128
    frame.mem.canRead (frame.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  let s := afterFinalMultiply call.cpu
  let delta := BitVec.ofNat 64 (8 * i.val)
  let addr := call.cpu.sp - 96#64 + delta
  have grant : call.cpu.mem.canRead addr 8 = true :=
    caller_region_read _ (savedFrame call.cpu) call.save_area_valid
      (fun p hit => call.stack.read p (call.save_area_inside p hit)) _ _ (by
        change 8 * i.val + 8 ≤ 96
        have := i.isLt
        omega)
  refine (release_readable s delta).trans ?_
  exact (congrArg (fun p : Addr => s.mem.canRead (p + delta) 8) call.suffix_stack).trans
    (call.final_can_read addr 8 grant)

private theorem Invocation.suffix_link {base : Addr} (call : Invocation base) :
    (releaseLocals (cleared (afterFinalMultiply call.cpu)) 128).mem.read64 (call.cpu.sp - 96#64 + 8#64) =
      call.cpu.readReg64 .lr :=
  (release_word (afterFinalMultiply call.cpu) (call.cpu.sp - 96#64 + 8#64)).trans (call.saved_words 1)

private theorem Invocation.suffix_view {base : Addr} (call : Invocation base) :
    decodedEvents release (afterFinalMultiply call.cpu) =
      suffixEvents (base + 192) (localsRegion call.cpu).base (call.cpu.sp - 96) (call.cpu.readReg64 .lr) := by
  obtain ⟨_, _, _, cursor, _, stack⟩ := call.final_native_call
  exact suffix_at (afterFinalMultiply call.cpu) (base + 192) (localsRegion call.cpu).base
    (call.cpu.sp - 96) (call.cpu.readReg64 .lr)
    cursor stack call.suffix_stack call.suffix_link call.suffix_aligned call.suffix_ready

theorem suffix_trace {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    decodedEvents release (afterFinalMultiply a.cpu) = decodedEvents release (afterFinalMultiply b.cpu) := by
  have eqTrace : suffixEvents (base + 192) (localsRegion a.cpu).base (a.cpu.sp - 96) (a.cpu.readReg64 .lr) =
      suffixEvents (base + 192) (localsRegion b.cpu).base (b.cpu.sp - 96) (b.cpu.readReg64 .lr) := by
    rw [same.local_base, same.stack, same.link]
  exact a.suffix_view.trans (eqTrace.trans b.suffix_view.symm)

theorem whole_events_public {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    wholeEvents a.cpu = wholeEvents b.cpu := by
  have first : firstEvents a.cpu = firstEvents b.cpu :=
    congrArg₂ List.append (prefix_trace a b same) (first_call_trace a b same)
  have upper : upperEvents a.cpu = upperEvents b.cpu :=
    congrArg₂ List.append (congrArg₂ List.append first (upper_arguments_trace a b same)) (upper_call_trace a b same)
  have sum : additionEvents a.cpu = additionEvents b.cpu :=
    congrArg₂ List.append (congrArg₂ List.append upper (addition_arguments_trace a b same)) (addition_call_trace a b same)
  have final : finalEvents a.cpu = finalEvents b.cpu :=
    congrArg₂ List.append (congrArg₂ List.append sum (final_arguments_trace a b same)) (final_call_trace a b same)
  exact congrArg₂ List.append final (suffix_trace a b same)

end Crypto.Ed25519.ScalarReduce.ARM64
