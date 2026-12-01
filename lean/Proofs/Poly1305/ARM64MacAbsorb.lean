import Proofs.Poly1305.ARM64MacInit

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite)
open Crypto.ChaCha20 (readBytes)

def macFullLength (n : Nat) : Nat := n / 16 * 16

def macKeyWords {base : Word} (call : MacInvocation base) : KeyWords :=
  readKeyWords call.cpu.mem (macKeyRegion call.cpu).base

def macLow {base : Word} (call : MacInvocation base) : Nat := (initWord (macKeyWords call) 3).toNat
def macHigh {base : Word} (call : MacInvocation base) : Nat := (initWord (macKeyWords call) 4).toNat

theorem length_fits {base : Word} (call : MacInvocation base) : call.message.bytes.size < 2 ^ 64 := by
  have available := call.messageExtent
  obtain ⟨header, _, _, count⟩ := call.layout
  change (call.cpu.readReg64 .x1).toNat + call.message.size ≤ 2 ^ 64 at available
  omega

theorem MacInvocation.payload_in_message {base : Word} (call : MacInvocation base) (i : Nat)
    (hi : i < call.message.bytes.size) :
    (macMessageRegion call.cpu call.message).Contains ((macPayloadRegion call.cpu call.message).base + BitVec.ofNat 64 i) := by
  change (macMessageRegion call.cpu call.message).Contains
    (call.cpu.readReg64 .x1 + BitVec.ofNat 64 call.message.offset + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ call.messageExtent
  obtain ⟨_, _, offset, count⟩ := call.layout
  change call.message.offset + i < call.message.size
  omega

theorem MacInvocation.payload_away {base : Word} (call : MacInvocation base) (i : Nat) (hi : i < call.message.bytes.size) :
    192 ≤ ((macPayloadRegion call.cpu call.message).base + BitVec.ofNat 64 i - (macStackRegion call.cpu).base).toNat :=
  caller_outside_delta _ call.stackExtent _ (fun onStack => call.stackMessage _ ⟨onStack, call.payload_in_message i hi⟩)

theorem initialized_untouched {base : Word} (call : MacInvocation base) (p : Word)
    (away : 192 ≤ (p - (macStackRegion call.cpu).base).toNat) :
    (macInitialMemory call).cells p = call.cpu.mem.cells p := by
  unfold macInitialMemory
  rw [initStateMemory_frame]
  · exact frame_untouched _ _ away
  · rw [workspace_base, Crypto.HMACSHA256.copy_offset_distance _ _ 16 (Nat.le_trans (by decide : 16 ≤ 192) away)]
    omega

theorem MacInvocation.initial_payload {base : Word} (call : MacInvocation base) :
    messageAt (macInitialMemory call) (macPayloadRegion call.cpu call.message).base call.message.bytes.size = call.message.bytes := by
  apply ByteArray.ext
  apply Array.ext
  · exact messageAt_size _ _ _
  · intro i left right
    have iFits : i < call.message.bytes.size := right
    change (messageAt (macInitialMemory call) (macPayloadRegion call.cpu call.message).base call.message.bytes.size)[i]'left =
      call.message.bytes[i]'right
    rw [messageAt_get, read8_of_cell _ (initialized_untouched call _ (call.payload_away i right))]
    change UInt8.ofBitVec (call.cpu.mem.read8
      (call.cpu.readReg64 .x1 + BitVec.ofNat 64 call.message.offset + BitVec.ofNat 64 i)) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have read := call.encoded.bytes ⟨i, iFits⟩
    change call.cpu.mem.read8 (call.cpu.readReg64 .x1 + BitVec.ofNat 64 (call.message.offset + i)) = _ at read
    rw [read, getElem!_pos call.message.bytes i iFits]
    rfl

theorem MacInvocation.initial_read {base : Word} (call : MacInvocation base) (p : Word) (w : Nat)
    (read : call.cpu.mem.canRead p w = true) : (macInitialMemory call).canRead p w = true := by
  unfold macInitialMemory initStateMemory frameMem
  apply writeWords_canRead
  exact writeWords_canRead _ _ _ _ _ _ read

theorem MacInvocation.initial_write {base : Word} (call : MacInvocation base) (p : Word) (w : Nat) :
    (macInitialMemory call).canWrite p w = call.cpu.mem.canWrite p w := by
  simp [macInitialMemory, initStateMemory, frameMem, writeWords_canWrite]

theorem stack_floor_aligned {base : Word} (call : MacInvocation base) :
    ((macStackRegion call.cpu).base).toNat % 16 = 0 := by
  have aligned : (call.cpu.sp &&& 15#64) = 0#64 := beq_iff_eq.mp call.stackAligned
  have m : call.cpu.sp.toNat % 16 = 0 := by
    have bits := congrArg BitVec.toNat aligned
    rw [BitVec.toNat_and] at bits
    change call.cpu.sp.toNat &&& (2 ^ 4 - 1) = 0 at bits
    simpa only [Nat.and_two_pow_sub_one_eq_mod] using bits
  change (call.cpu.sp - 192#64).toNat % 16 = 0
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem mac_full_args_checked : checkStraightLine macImage 64 macFullArgs = true := by decide +kernel

private theorem mac_full_args_public_registers (s : Arm64.State) :
    let out := runDecoded macFullArgs s
    out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧
      out.readReg64 .x22 = s.readReg64 .x22 := by
  simp (config := {decide := true}) [macFullArgs, addImm, macMove, macMaskFull, setReg, runDecoded,
    Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.execLogicalImm, Arm64.execAddSubImm, Arm64.execMoveWide,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2,
    Arm64.Reg.x3, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, addWithCarry64_add]

structure MacFullResult (base : Word) (call : MacInvocation base) (u : Arm64.State) : Prop where
  pc : u.pc = LinkedRoutine.authenticate.address base + 84#64
  running : u.status = .Running
  sp : u.sp = macWorkspace call.cpu
  source : u.readReg64 .x20 = (macPayloadRegion call.cpu call.message).base
  tag : u.readReg64 .x21 = (macTagRegion call.cpu).base
  count : u.readReg64 .x22 = BitVec.ofNat 64 call.message.bytes.size
  accumulator : stateAccumulator u.mem (macWorkspace call.cpu) = nativeAbsorb (macLow call) (macHigh call) 0
    (messageChunks (call.message.bytes.extract 0 (macFullLength call.message.bytes.size))) true
  reduced : stateAccumulator u.mem (macWorkspace call.cpu) < 4 * radix ^ 2 + radix
  frame : ∀ p, 16 ≤ (p - (macStackRegion call.cpu).base).toNat → 24 ≤ (p - macWorkspace call.cpu).toNat →
    u.mem.cells p = (macInitialMemory call).cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12500000 in
theorem mac_absorb_full {base : Word} (call : MacInvocation base) :
    ∃ out events, LinkedExecution base call.cpu events out ∧
      events.length ≤ 51 + 90 * macFullLength call.message.bytes.size ∧ MacFullResult base call out ∧
      ∃ init full, HelperTrace base .macInit (initArgs base call.traceInput) init ∧
        HelperTrace base .macFull (fullArgs base call.traceInput) full ∧
        events = startEvents call.traceInput ++ init ++ emptyEvents (call.traceInput.entry + 64#64) call.traceInput.localSP 4 ++ full := by
  obtain ⟨init, first, begun, firstLen, state, initEvents, initTrace, firstTrace⟩ := mac_initialize call
  let entered := runDecoded macFullArgs init
  let label := CallId.macFull
  let called := label.enter entered
  obtain ⟨arg0, arg1, count, padBit, memory, stack, nextPC, running⟩ := mac_full_args_effect init
  have statePtr : called.readReg64 .x0 = macWorkspace call.cpu := (label.statePointer entered).trans (arg0.trans state.sp)
  have msgPtr : called.readReg64 .x1 = (macPayloadRegion call.cpu call.message).base :=
    (label.secondArgument entered).trans (arg1.trans state.source)
  have outMem : called.mem = macInitialMemory call := (label.memory entered).trans (memory.trans state.memory)
  have outStack : called.sp = macWorkspace call.cpu := (label.stack entered).trans (stack.trans state.sp)
  have scratch : stackFloor called = (macStackRegion call.cpu).base := by
    rw [stackFloor, outStack, macWorkspace, macStackRegion, BitVec.sub_sub]
    rfl
  have total : (init.readReg64 .x22).toNat = call.message.bytes.size := by
    rw [state.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (length_fits call)]
  have len : remaining called = macFullLength call.message.bytes.size := by
    unfold remaining macFullLength
    rw [show called.readReg64 .x2 = entered.readReg64 .x2 from label.gpr entered 2#5 (by decide)]
    rw [count, total]
  have padded : called.readReg64 .x3 = BitVec.ofNat 64 true.toNat :=
    (label.gpr entered 3#5 (by decide)).trans padBit
  have word (i : Nat) (hi : i < 8) : limb called i = initWord (macKeyWords call) i := by
    unfold limb
    rw [outMem, statePtr, macInitialMemory]
    exact initStateMemory_limb _ _ _ i hi
  have startAcc : stateAccumulator called.mem (called.readReg64 .x0) = 0 := by
    have zero : called.mem.read64 (called.readReg64 .x0) = 0#64 := by simpa [limb, initWord] using word 0 (by decide)
    have one : called.mem.read64 (called.readReg64 .x0 + 8#64) = 0#64 := by simpa [limb, initWord] using word 1 (by decide)
    have two : called.mem.read64 (called.readReg64 .x0 + 16#64) = 0#64 := by simpa [limb, initWord] using word 2 (by decide)
    rw [stateAccumulator, zero, one, two]
    rfl
  have payload (i w : Nat) (within : i + w ≤ remaining called) :
      called.mem.canRead (called.readReg64 .x1 + BitVec.ofNat 64 i) w = true := by
    rw [msgPtr, outMem]
    apply call.initial_read
    apply caller_region_read _ _ call.payloadExtent call.payloadRead
    have fit : macFullLength call.message.bytes.size ≤ call.message.bytes.size := Nat.div_mul_le_self _ _
    rw [len] at within
    exact Nat.le_trans within fit
  have entry : BlocksEntry called true := by
    refine ⟨⟨?_, ?_, by rw [← stackFloor, scratch]; exact stack_floor_aligned call⟩, padded,
      by rw [startAcc]; decide, ?_, ?_, ?_, ?_, ?_, ?_, payload, ?_, ?_⟩
    · intro i hi
      rw [statePtr, outMem, workspace_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.initial_read _ _ (call.stack_canRead (16 + 8 * i) 8 (by omega))
    · intro i hi
      rw [statePtr, outMem, workspace_base, BitVec.add_assoc, ← BitVec.ofNat_add, call.initial_write]
      exact call.stack_canWrite (16 + 8 * i) 8 (by omega)
    · rw [word 3 (by decide)]; exact clampLow_lt _
    · rw [word 4 (by decide)]; exact clampHigh_lt _
    · rw [word 4 (by decide)]; exact clampHigh_divisible _
    · rw [word 5 (by decide), word 4 (by decide)]
      exact clampHigh_scaled _
    · intro i w hi
      rw [scratch, outMem]
      exact call.initial_read _ _ (call.stack_canRead i w (by omega))
    · intro i w hi
      rw [scratch, outMem, call.initial_write]
      exact call.stack_canWrite i w (by omega)
    · intro i hi
      rw [msgPtr, scratch]
      have fit : macFullLength call.message.bytes.size ≤ call.message.bytes.size := Nat.div_mul_le_self _ _
      rw [len] at hi
      exact Nat.le_trans (by decide : 16 ≤ 192) (call.payload_away i (hi.trans_le fit))
    · intro i hi
      rw [statePtr, scratch, workspace_base, BitVec.add_assoc, address_delta, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]
      omega
  have atCall : entered.pc = LinkedRoutine.authenticate.address base + 80#64 := by
    rw [nextPC, state.pc, BitVec.add_assoc]
    rfl
  have program := begun.keeps_code _ (call.code .authenticate (by simp [macRoutines]))
  obtain ⟨middle, setup⟩ := fragment_replay mac_full_args_checked state.pc program (running.trans state.live)
  have prep := setup.linked (routine := .authenticate) (checkStraightLine_permitted mac_full_args_checked)
  have site : CallReady base label entered := ⟨atCall, running.trans state.live, prep.keeps_code _ program,
    prep.keeps_code _ (begun.keeps_code _ (call.code .absorb (by simp [macRoutines])))⟩
  obtain ⟨out, last, run, calls, result, body⟩ := blocks_call label entered site rfl true entry
  obtain ⟨keptSource, keptTag, keptLength⟩ := mac_full_args_public_registers init
  have fullMessage : messageAt called.mem (called.readReg64 .x1) (remaining called) =
      call.message.bytes.extract 0 (macFullLength call.message.bytes.size) := by
    rw [msgPtr, outMem, len, ← call.initial_payload, messageAt_extract]
    have floor : macFullLength call.message.bytes.size ≤ call.message.bytes.size := Nat.div_mul_le_self _ _
    simp only [messageAt_size]
    rw [Nat.min_eq_left floor, Nat.sub_zero, BitVec.add_zero]
  have acc := result.exactAccumulator
  change stateAccumulator out.mem (called.readReg64 .x0) = _ at acc
  rw [startAcc, fullMessage, word 3 (by decide), word 4 (by decide), statePtr] at acc
  refine ⟨out, first ++ middle ++ last, (begun.append prep).append run.replay, ?_,
    ⟨run.returns, run.replay.final_running, run.sp.trans (stack.trans state.sp),
      (run.keeps_gpr ⟨2, by decide⟩ (by decide)).trans (keptSource.trans state.source),
      (run.keeps_gpr ⟨3, by decide⟩ (by decide)).trans (keptTag.trans state.tag),
      (run.keeps_gpr ⟨4, by decide⟩ (by decide)).trans (keptLength.trans state.count), acc, ?_, ?_⟩, ?_⟩
  · rw [List.length_append, List.length_append, firstLen, setup.event_count]
    have setupCost : macFullArgs.length = 4 := by decide
    change last.length ≤ 90 * remaining called + 12 at calls
    rw [len] at calls
    omega
  · exact statePtr ▸ result.reduced
  · intro p outsideScratch outsideState
    have stable := result.frame p (by rwa [scratch]) (by rwa [statePtr])
    rw [outMem] at stable
    exact stable
  · refine ⟨initEvents, last, initTrace, body.blocks_trace site rfl (stack.trans state.sp)
      (arg0.trans state.sp) (arg1.trans state.source) len, ?_⟩
    rw [firstTrace, setup.decoded_events, mac_full_args_events, state.pc, state.sp]
    rfl

end Crypto.Poly1305.ARM64
