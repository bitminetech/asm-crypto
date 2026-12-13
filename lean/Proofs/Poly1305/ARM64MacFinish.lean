import Proofs.Poly1305.ARM64MacTailCall

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister restored_register restoreState restoreRegs
  read64_eq_of_cells writeWords_word stack_mask decodedEvents decodedEvents_append restoreCode
  restore_code_events frameReturnEvents)
open Crypto.ChaCha20 (readBytes)
open EthLib.Cryptography.ChaCha20Poly1305 (poly1305)

def macFinish : List Arm64.Instr := setReg .x0 0 :: callerLeave 96

theorem mac_emit_args_checked : checkStraightLine macImage 180 macEmitArgs = true := by decide +kernel
theorem mac_finish_checked : checkStraightLine macImage 192 macFinish = true := by decide +kernel

private theorem MacInvocation.tag_away {base : Word} (call : MacInvocation base) (p : Word)
    (inside : (macStackRegion call.cpu).Contains p) : 16 ≤ (p - (macTagRegion call.cpu).base).toNat :=
  caller_outside_delta _ call.tagExtent p (fun member => call.stackTag p ⟨inside, member⟩)

set_option maxRecDepth 8192 in
private theorem local_word {base : Word} (call : MacInvocation base) {u : Arm64.State}
    (facts : MacAbsorbed base call u) (i : Nat) (hi : i < 8) (lo : 3 ≤ i) :
    u.mem.read64 (macWorkspace call.cpu + BitVec.ofNat 64 (8 * i)) = initWord (macKeyWords call) i := by
  rw [← initStateMemory_limb (frameMem call.cpu 96#64) (macWorkspace call.cpu) (macKeyWords call) i hi]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have jBound := j.isLt
  have offset : (macWorkspace call.cpu + BitVec.ofNat 64 (8 * i + j.val) - macWorkspace call.cpu).toNat =
      8 * i + j.val := by rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine (facts.frame (macWorkspace call.cpu + BitVec.ofNat 64 (8 * i + j.val)) ?_ ?_ ?_).trans (macFull_workspace_frame call (8 * i + j.val) (by omega))
  · rw [workspace_base, BitVec.add_assoc, ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [offset]; omega
  · have eq : macWorkspace call.cpu + BitVec.ofNat 64 (8 * i + j.val) - macTailBuffer call.cpu =
        BitVec.ofNat 64 (8 * i + j.val) - 64#64 := sub_common_base _ _ _
    rw [eq, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * i + j.val < 2 ^ 64)]
    change 32 ≤ (2 ^ 64 - 64 + (8 * i + j.val)) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

structure MacTagReady (base : Word) (call : MacInvocation base) (u : Arm64.State) : Prop where
  pc : u.pc = LinkedRoutine.authenticate.address base + 192#64
  running : u.status = .Running
  sp : u.sp = macWorkspace call.cpu
  tag : readBytes u.mem (macTagRegion call.cpu).base 16 = poly1305 call.key call.message.bytes
  frame : ∀ p, 16 ≤ (p - (macTagRegion call.cpu).base).toNat →
    16 ≤ (p - (macStackRegion call.cpu).base).toNat → 24 ≤ (p - macWorkspace call.cpu).toNat →
    32 ≤ (p - macTailBuffer call.cpu).toNat → u.mem.cells p = (macFullMemory call).cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
theorem mac_emit_tag {base : Word} (call : MacInvocation base) :
    ∃ out events, LinkedExecution base call.cpu events out ∧
      events.length ≤ 1617 + 90 * macFullLength call.message.bytes.size ∧ MacTagReady base call out ∧
      ∃ init full tail emit, HelperTrace base .macInit (initArgs base call.traceInput) init ∧
        HelperTrace base .macFull (fullArgs base call.traceInput) full ∧ MacTailTrace base call.traceInput tail ∧
        HelperTrace base .macEmit (emitArgs base call.traceInput) emit ∧
        events = startEvents call.traceInput ++ init ++ fullPreparationEvents (call.traceInput.entry + 64#64) call.traceInput.localSP ++
          full ++ guardEvents call.traceInput ++ tail ++ emptyEvents (call.traceInput.entry + 180#64) call.traceInput.localSP 2 ++ emit := by
  obtain ⟨absorbed, first, run, bound, facts, initEvents, fullEvents, tailEvents, initTrace, fullTrace, tailTrace, firstTrace⟩ :=
    mac_absorb_all call
  let ready := runDecoded macEmitArgs absorbed
  obtain ⟨r0, r1, memory, stack, running, moved⟩ := mac_emit_args_effect absorbed
  have state : ready.readReg64 .x0 = macWorkspace call.cpu := r0.trans facts.sp
  have tag : ready.readReg64 .x1 = (macTagRegion call.cpu).base := r1.trans facts.tag
  have pc : ready.pc = LinkedRoutine.authenticate.address base + 188#64 := by
    rw [moved, facts.pc, BitVec.add_assoc]
    rfl
  have live := running.trans facts.running
  obtain ⟨setup, prep⟩ := fragment_replay mac_emit_args_checked facts.pc
    (run.keeps_code _ (call.code .authenticate (by simp [macRoutines]))) live
  have started := run.append (prep.linked (routine := .authenticate) (checkStraightLine_permitted mac_emit_args_checked))
  let label := CallId.macEmit
  let called := label.enter ready
  have read (i : Nat) (hi : i + 8 ≤ 64) :
      called.mem.canRead (called.readReg64 .x0 + BitVec.ofNat 64 i) 8 = true := by
    rw [label.memory, label.statePointer, state, workspace_base, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact started.keeps_read _ _ (call.stack_canRead (16 + i) 8 (by omega))
  have write (i : Nat) (hi : i + 8 ≤ 16) :
      called.mem.canWrite (called.readReg64 .x1 + BitVec.ofNat 64 i) 8 = true := by
    rw [label.memory, label.secondArgument, tag, started.keeps_write]
    exact caller_region_write _ _ call.tagExtent call.tagWrite i 8 hi
  have entry : EmitMemory called := ⟨by simpa using read 0 (by decide), read 8 (by decide), read 16 (by decide),
    read 48 (by decide), read 56 (by decide), by simpa using write 0 (by decide), write 8 (by decide)⟩
  have good : CallReady base label ready := ⟨pc, live,
    started.keeps_code _ (call.code .authenticate (by simp [macRoutines])),
    started.keeps_code _ (call.code .emit (by simp [macRoutines]))⟩
  have bounded : stateAccumulator ready.mem (ready.readReg64 .x0) < 2 * modulus := by
    rw [state, memory]
    exact folded_fits_emit facts.reduced
  obtain ⟨tagged, second, emitted, cost, result, frame, body⟩ := emit_call label ready good rfl entry bounded
  have r : macLow call + radix * macHigh call = EthLib.Cryptography.ChaCha20Poly1305.clampR call.key := by
    have ref := readKeyWords_clamp call.cpu.mem (macKeyRegion call.cpu).base
    rw [call.keyBytes] at ref
    exact ref
  have addend : stateAddend ready.mem (ready.readReg64 .x0) = keyAddend call.key := by
    rw [state, memory, stateAddend, local_word call facts 6 (by decide) (by decide),
      local_word call facts 7 (by decide) (by decide)]
    have ref := readKeyWords_addend call.cpu.mem (macKeyRegion call.cpu).base
    rw [call.keyBytes] at ref
    exact ref
  have finalTag := result
  rw [tag, addend, state, memory, facts.accumulator] at finalTag
  rw [mac_tag _ _ _ _ _ r (clampHigh_divisible _) rfl] at finalTag
  refine ⟨tagged, first ++ setup ++ second, started.append emitted.replay, ?_,
    ⟨emitted.returns, emitted.replay.final_running, emitted.sp.trans (stack.trans facts.sp), finalTag, ?_⟩, ?_⟩
  · rw [List.length_append, List.length_append, cost, prep.event_count]
    have : macEmitArgs.length = 2 := by decide
    omega
  · intro p a b c d
    rw [frame p (by rwa [tag]), memory]
    exact facts.frame p b c d
  · refine ⟨initEvents, fullEvents, tailEvents, second, initTrace, fullTrace, tailTrace,
      body.emit_trace good rfl (stack.trans facts.sp) state tag, ?_⟩
    rw [firstTrace, prep.decoded_events, mac_emit_args_events, facts.pc, facts.sp]
    rfl

private theorem finish_release (s : Arm64.State) :
    let ready := releaseLocals (runDecoded [setReg .x0 0] s) 96
    ready.readReg64 .x0 = 0#64 ∧ ready.sp = s.sp + 96#64 ∧ ready.mem = s.mem ∧ ready.status = s.status := by
  simp (config := {decide := true}) [setReg, releaseLocals, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide,
    Arm64.State.writeReg, Arm64.State.readReg64, Arm64.Reg.x0, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem release_events (s : Arm64.State) :
    decodedEvents [setReg .x0 0, addImm .sp .sp 96] s =
      [nextEvent s.pc s.sp, ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp + 96#64, []⟩] := by
  simp [setReg, addImm, decodedEvents, nextEvent, instructionObservation, dataAccesses, Arm64.execInstWithSvc,
    Arm64.execMoveWide, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x0,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, addWithCarry64_add, BitVec.add_assoc]

private theorem saved_word {base : Word} (call : MacInvocation base) {s : Arm64.State} (facts : MacTagReady base call s)
    (i : Fin 12) : s.mem.read64 (call.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      call.cpu.readReg64 (savedRegister i.val) := by
  trans (frameMem call.cpu 96#64).read64 (call.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val))
  · apply read64_eq_of_cells
    intro j
    let k := 112 + (8 * i.val + j.val)
    have jBound := j.isLt
    have iBound := i.isLt
    have kFits : k < 208 := by dsimp [k]; omega
    have addr : call.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val =
        (macStackRegion call.cpu).base + BitVec.ofNat 64 k := by
      rw [save_base, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [addr]
    have dist : ((macStackRegion call.cpu).base + BitVec.ofNat 64 k - (macStackRegion call.cpu).base).toNat = k := by
      rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have inStack := caller_region_contains_offset _ call.stackExtent k kFits
    have rel (off : Nat) (fit : off ≤ k) :
        ((macStackRegion call.cpu).base + BitVec.ofNat 64 k - ((macStackRegion call.cpu).base + BitVec.ofNat 64 off)).toNat =
          k - off := by rw [copy_offset_distance _ _ off (by rwa [dist]), dist]
    have stateDist := rel 16 (by dsimp [k]; omega)
    have bufferDist := rel 80 (by dsimp [k]; omega)
    rw [← workspace_base] at stateDist
    rw [← tail_buffer_base] at bufferDist
    rw [facts.frame _ (call.tag_away _ inStack) (by rw [dist]; dsimp [k]; omega)
      (by rw [stateDist]; dsimp [k]; omega) (by rw [bufferDist]; dsimp [k]; omega),
      macFull_after_control call _ (by rw [dist]; dsimp [k]; omega), macInitialMemory, initStateMemory_frame]
    rw [stateDist]
    dsimp [k]
    omega
  · exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

structure MacSerial (base : Word) (call : MacInvocation base) (u : Arm64.State) : Prop where
  running : u.status = .Running
  returns : u.pc = call.cpu.readReg64 .lr
  status : u.readReg64 .x0 = 0#64
  stack : u.sp = call.cpu.sp
  restored : ∀ i : Fin 12, u.readReg64 (savedRegister i.val) = call.cpu.readReg64 (savedRegister i.val)
  tag : readBytes u.mem (macTagRegion call.cpu).base 16 = poly1305 call.key call.message.bytes
  frame : ∀ p, 16 ≤ (p - (macTagRegion call.cpu).base).toNat →
    208 ≤ (p - (macStackRegion call.cpu).base).toNat → u.mem.cells p = call.cpu.mem.cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 17000000 in
theorem run_mac {base : Word} (call : MacInvocation base) :
    ∃ out events, LinkedExecution base call.cpu events out ∧
      events.length ≤ 1626 + 90 * macFullLength call.message.bytes.size ∧ MacSerial base call out ∧
      MacTrace base call.traceInput events := by
  obtain ⟨tagged, first, run, bound, facts, initEvents, fullEvents, finalTail, emitEvents, initTrace, fullTrace,
    tailTrace, emitTrace, headTrace⟩ := mac_emit_tag call
  let zero := runDecoded [setReg .x0 0] tagged
  let ready := releaseLocals zero 96
  let out := runDecoded macFinish tagged
  obtain ⟨zeroResult, stack, memory, live⟩ := finish_release tagged
  have readySP : ready.sp = call.cpu.sp - 96#64 := by
    rw [stack, facts.sp, macWorkspace]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have alignment : ((zero.sp + (96#12).zeroExtend 64) &&& 15#64 == 0#64) = true := by
    change (ready.sp &&& 15#64 == 0#64) = true
    rw [readySP, save_base]
    apply beq_iff_eq.mpr
    apply stack_mask
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have := stack_floor_aligned call
    omega
  have reads (i : Fin 12) :
      zero.mem.canRead (zero.sp + (96#12).zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change ready.mem.canRead (ready.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [memory, readySP, save_base, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact run.keeps_read _ _ (call.stack_canRead _ _ (by have := i.isLt; omega))
  have finish : out = restoreState ready 96#64 := by
    change runDecoded (callerLeave 96) zero = _
    exact leave_caller _ _ alignment reads
  have done : out.status = .Running := by
    rw [finish]
    exact live.trans facts.running
  obtain ⟨second, epilogue⟩ := fragment_replay mac_finish_checked facts.pc
    (run.keeps_code _ (call.code .authenticate (by simp [macRoutines]))) done
  have link : out.pc = call.cpu.readReg64 .lr := by
    rw [finish]
    change ready.mem.read64 (ready.sp + 8#64) = _
    rw [memory, readySP]
    exact saved_word call facts ⟨1, by decide⟩
  have returnStack : out.sp = call.cpu.sp := by
    rw [finish]
    change ready.sp + 96#64 = _
    rw [readySP, BitVec.sub_add_cancel]
  have status : out.readReg64 .x0 = 0#64 := by
    rw [finish]
    have same : (restoreState ready 96#64).readReg64 .x0 = ready.readReg64 .x0 := by
      simp (config := {decide := true}) [restoreState, restoreRegs, Arm64.State.setPC, Arm64.State.readReg64,
        Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x19,
        Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25,
        Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.x29, Arm64.Reg.lr]
    exact same.trans zeroResult
  have finalMem : out.mem = tagged.mem := by rw [finish]; exact memory
  refine ⟨out, first ++ second, run.append (epilogue.linked (routine := .authenticate)
    (checkStraightLine_permitted mac_finish_checked)), ?_, ⟨done, link, status,
    returnStack, ?_, by rw [finalMem]; exact facts.tag, ?_⟩, ?_⟩
  · rw [List.length_append, epilogue.event_count]
    have : macFinish.length = 9 := by decide
    omega
  · intro i
    rw [finish, restored_register, memory, readySP]
    exact saved_word call facts i
  · intro p a b
    rw [finalMem, facts.frame p a (by omega),
      macFull_frame call p b, initialized_untouched call p b]
    · rw [workspace_base, copy_offset_distance _ _ 16 (by omega)]; omega
    · rw [tail_buffer_base, copy_offset_distance _ _ 80 (by omega)]; omega
  · have readyAligned : ready.spAligned = true := alignment
    have readyPC : ready.pc = LinkedRoutine.authenticate.address base + 200#64 := by
      simp [ready, zero, releaseLocals, runDecoded, setReg, Arm64.execInstWithSvc, Arm64.execMoveWide,
        Arm64.State.writeReg, Arm64.Reg.x0, facts.pc, BitVec.add_assoc]
    have readyLink : ready.mem.read64 (ready.sp + 8#64) = call.cpu.readReg64 .lr := by
      rw [memory, readySP]
      exact saved_word call facts ⟨1, by decide⟩
    have atRestore : runDecoded [setReg .x0 0, addImm .sp .sp 96] tagged = ready := by
      change Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 96) zero = ready
      exact release_locals _ _
    have tail : second = returnEvents call.traceInput := by
      rw [epilogue.decoded_events]
      change decodedEvents ([setReg .x0 0, addImm .sp .sp 96] ++ restoreCode 96#64) tagged = _
      rw [decodedEvents_append, atRestore, release_events, restore_code_events _ _ readyAligned reads,
        readyLink, readyPC, readySP, facts.pc, facts.sp, returnEvents, BitVec.add_assoc, BitVec.add_assoc]
      have stack : macWorkspace call.cpu + 96#64 = call.cpu.sp - 96#64 := by
        rw [macWorkspace]
        simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [stack]
      rfl
    exact ⟨initEvents, fullEvents, finalTail, emitEvents, initTrace, fullTrace, tailTrace, emitTrace, by rw [headTrace, tail]⟩

end Crypto.Poly1305.ARM64
