import Proofs.Poly1305.ARM64MacAbsorb
import Proofs.Poly1305.ARM64LinkedPermissions

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells stack_mask)

def macRemainder {base : Word} (call : MacInvocation base) : ByteArray :=
  call.message.bytes.extract (macFullLength call.message.bytes.size) call.message.bytes.size

theorem mac_remainder_size {base : Word} (call : MacInvocation base) :
    (macRemainder call).size = call.message.bytes.size % 16 := by
  rw [macRemainder, ByteArray.size_extract, Nat.min_self, macFullLength]
  exact Nat.mod_eq_sub_div_mul.symm

theorem sub_common_base (a b c : Word) : a + b - (a + c) = b - c := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [BitVec.add_comm (b - c) (a + c), BitVec.add_assoc, BitVec.add_comm c (b - c), BitVec.sub_add_cancel]

def macTailBuffer (s : Arm64.State) : Word := macWorkspace s + 64#64

theorem tail_buffer_base (s : Arm64.State) : macTailBuffer s = (macStackRegion s).base + 80#64 := by
  rw [macTailBuffer, workspace_base, BitVec.add_assoc]
  rfl

theorem mac_tail_guard_checked : checkStraightLine macImage 96 macTailGuard = true := by decide +kernel

private theorem guard_public_registers (s : Arm64.State) :
    let out := runDecoded macTailGuard s
    out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧
      out.readReg64 .x22 = s.readReg64 .x22 := by
  simp (config := {decide := true}) [macTailGuard, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalImm,
    Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg, Arm64.ConditionHolds,
    Arm64.Reg.x9, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22]
  all_goals split <;> simp_all

private theorem mac_tail_input {base : Word} (call : MacInvocation base) (s : Arm64.State)
    (source : s.readReg64 .x20 = (macPayloadRegion call.cpu call.message).base)
    (count : s.readReg64 .x22 = BitVec.ofNat 64 call.message.bytes.size) :
    tailInput s = (macPayloadRegion call.cpu call.message).base + BitVec.ofNat 64 (macFullLength call.message.bytes.size) := by
  unfold tailInput
  rw [source, count]
  congr 1
  have bits (n : Word) : n &&& (-16#64) = n >>> (4 : Nat) <<< (4 : Nat) := by bv_kernel
  rw [bits, ← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat, macFullLength]
  have fit := length_fits call
  rw [Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) fit)]

structure MacAbsorbed (base : Word) (call : MacInvocation base) (u : Arm64.State) : Prop where
  pc : u.pc = LinkedRoutine.authenticate.address base + 180#64
  running : u.status = .Running
  sp : u.sp = macWorkspace call.cpu
  tag : u.readReg64 .x21 = (macTagRegion call.cpu).base
  accumulator : stateAccumulator u.mem (macWorkspace call.cpu) =
    macAccumulator (macLow call) (macHigh call) call.message.bytes
  reduced : stateAccumulator u.mem (macWorkspace call.cpu) < 4 * radix ^ 2 + radix
  frame : ∀ p, 16 ≤ (p - (macStackRegion call.cpu).base).toNat → 24 ≤ (p - macWorkspace call.cpu).toNat →
    32 ≤ (p - macTailBuffer call.cpu).toNat → u.mem.cells p = (macFullMemory call).cells p

private theorem mac_guarded_accumulator {base : Word} (call : MacInvocation base) (s : Arm64.State)
    (facts : MacFullResult base call s) (taken : (macRemainder call).size = 0) :
    stateAccumulator s.mem (macWorkspace call.cpu) = macAccumulator (macLow call) (macHigh call) call.message.bytes := by
  unfold macAccumulator
  change _ = if (macRemainder call).size = 0 then _ else _
  rw [if_pos taken]
  exact facts.accumulator

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10500000 in
theorem mac_absorb_all {base : Word} (call : MacInvocation base) :
    ∃ out events, LinkedExecution base call.cpu events out ∧
      events.length ≤ 1600 + 90 * macFullLength call.message.bytes.size ∧ MacAbsorbed base call out ∧
      ∃ init full tail, HelperTrace base .macInit (initArgs base call.traceInput) init ∧
        HelperTrace base .macFull (fullArgs base call.traceInput) full ∧ MacTailTrace base call.traceInput tail ∧
        events = startEvents call.traceInput ++ init ++ fullPreparationEvents (call.traceInput.entry + 64#64) call.traceInput.localSP ++
          full ++ guardEvents call.traceInput ++ tail := by
  obtain ⟨full, first, run, cost, state, initEvents, fullEvents, initTrace, fullTrace, firstTrace⟩ := mac_absorb_full call
  let ready := runDecoded macTailGuard full
  let rest := (macRemainder call).size
  have countFit := length_fits call
  obtain ⟨tailCount, nextPC, memory, stack, awake⟩ := mac_tail_guard_effect full
  rw [state.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt countFit, ← mac_remainder_size call] at tailCount nextPC
  obtain ⟨source, tag, count⟩ := guard_public_registers full
  have tailStack : ready.sp = macWorkspace call.cpu := stack.trans state.sp
  have tailTag := tag.trans state.tag
  have live := awake.trans state.running
  have code := run.keeps_code _ (call.code .authenticate (by simp [macRoutines]))
  obtain ⟨branch, checked⟩ := fragment_replay mac_tail_guard_checked state.pc code live
  have fork := checked.linked (routine := .authenticate) (checkStraightLine_permitted mac_tail_guard_checked)
  have branchLen : branch.length = 2 := checked.event_count
  have start := run.append fork
  have guardTrace : branch = guardEvents call.traceInput := by
    rw [checked.decoded_events]
    apply guard_model call.traceInput full state.pc state.sp
    rw [mac_remainder_size call] at nextPC
    exact nextPC
  by_cases empty : rest = 0
  · have atEmit : ready.pc = LinkedRoutine.authenticate.address base + 180#64 := by
      rw [nextPC, if_pos empty, state.pc, BitVec.add_assoc]
      rfl
    refine ⟨ready, first ++ branch, start, ?_,
      ⟨atEmit, live, tailStack, tailTag, ?_, ?_, fun p a b _ => ?_⟩, ?_⟩
    · rw [List.length_append, branchLen]
      omega
    · rw [memory]
      exact mac_guarded_accumulator call full state empty
    · rw [memory]
      exact state.reduced
    · rw [memory]
      exact state.frame p a b
    · refine ⟨initEvents, fullEvents, [], initTrace, fullTrace, ?_, ?_⟩
      · unfold MacTailTrace
        have zero : call.traceInput.tailLength = 0 := by
          change call.message.bytes.size % 16 = 0
          rwa [← mac_remainder_size call]
        rw [if_pos zero]
      · rw [firstTrace, guardTrace, List.append_nil]
  have remainder : rest = call.message.bytes.size % 16 := mac_remainder_size call
  have tailShort : rest < 16 := by rw [remainder]; omega
  have tailPC : ready.pc = LinkedRoutine.authenticate.address base + 104#64 := by
    rw [nextPC, if_neg empty, state.pc, BitVec.add_assoc]
    rfl
  have tailBytes : macTailCount ready = rest := tailCount
  have buffer : macTailStart ready = macTailBuffer call.cpu := by rw [macTailStart, tailStack, macTailBuffer]
  have inputAddr := mac_tail_input call ready (source.trans state.source) (count.trans state.count)
  have tailIndex (i : Nat) (hi : i < rest) : macFullLength call.message.bytes.size + i < call.message.bytes.size := by
    rw [remainder, Nat.mod_eq_sub_div_mul] at hi
    have fits := Nat.div_mul_le_self call.message.bytes.size 16
    unfold macFullLength
    omega
  have inputCells (i : Nat) (hi : i < rest) :
      ready.mem.cells (tailInput ready + BitVec.ofNat 64 i) =
        (macInitialMemory call).cells (tailInput ready + BitVec.ofNat 64 i) := by
    rw [memory]
    have outside : 208 ≤ (tailInput ready + BitVec.ofNat 64 i - (macStackRegion call.cpu).base).toNat := by
      rw [inputAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.payload_away _ (tailIndex i hi)
    refine (state.frame _ (by omega) ?_).trans (macFull_frame call _ outside)
    rw [workspace_base, copy_offset_distance _ _ 16 (by omega)]
    omega
  have tailMessage : messageAt ready.mem (tailInput ready) (macTailCount ready) = macRemainder call := by
    rw [tailBytes]
    calc
      _ = messageAt (macInitialMemory call) (tailInput ready) rest :=
        messageAt_congr (fun i hi => read8_of_cell _ (inputCells i hi))
      _ = macRemainder call := by
        rw [inputAddr, macRemainder, remainder, Nat.mod_eq_sub_div_mul]
        conv_rhs => rw [← call.initial_payload]
        rw [messageAt_extract, messageAt_size, Nat.min_self, macFullLength]
  have stackAligned : (macWorkspace call.cpu).toNat % 16 = 0 := by
    rw [workspace_base, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
    have := stack_floor_aligned call
    omega
  have grant : MacTailEntry ready := by
    refine ⟨?_, tailBytes ▸ tailShort, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Arm64.State.spAligned
      rw [tailStack, stack_mask _ stackAligned]
      rfl
    · rw [tailBytes]; omega
    · rw [start.keeps_write, buffer, tail_buffer_base]
      exact call.stack_canWrite 80 8 (by decide)
    · rw [start.keeps_write, buffer, tail_buffer_base, BitVec.add_assoc]
      exact call.stack_canWrite 88 8 (by decide)
    · intro i inside
      rw [tailBytes] at inside
      apply start.keeps_read
      rw [inputAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_read _ _ call.payloadExtent call.payloadRead _ 1 (by
        change macFullLength call.message.bytes.size + i + 1 ≤ call.message.bytes.size
        have := tailIndex i inside
        omega)
    · intro i hi
      rw [start.keeps_write, buffer, tail_buffer_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_canWrite (80 + i) 1 (by omega)
    · rw [start.keeps_write, tailStack, ← show macFullControl call = macControl (macWorkspace call.cpu) from rfl,
        mac_control_base]
      exact call.stack_canWrite 96 8 (by decide)
    · rw [start.keeps_write, tailStack, ← show macFullControl call = macControl (macWorkspace call.cpu) from rfl,
        mac_control_base, BitVec.add_assoc]
      exact call.stack_canWrite 104 8 (by decide)
    · intro i inside
      rw [tailBytes] at inside
      have away : 208 ≤ (tailInput ready + BitVec.ofNat 64 i - (macStackRegion call.cpu).base).toNat := by
        rw [inputAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact call.payload_away _ (tailIndex i inside)
      rw [buffer, tail_buffer_base, copy_offset_distance _ _ 80 (by omega)]
      omega
  obtain ⟨prepared, second, prep, prepCost, facts, prepTrace⟩ := prepare_mac_tail ready grant tailPC
    (start.keeps_code _ (call.code .authenticate (by simp [macRoutines]))) live
  have allowed : (macPreparePath (macTailCount ready)).all localInstruction = true := by
    simp [macPreparePath, checkStraightLine_permitted mac_tail_setup_checked,
      checkStraightLine_permitted mac_tail_args_checked, mac_copy_local]
  have beforeCall := start.append (prep.linked (routine := .authenticate) allowed)
  let label := CallId.macTail
  let called := label.enter prepared
  have callSP : called.sp = macWorkspace call.cpu := (label.stack prepared).trans (facts.sp.trans tailStack)
  have scratch : stackFloor called = (macStackRegion call.cpu).base := by
    rw [stackFloor, callSP, macWorkspace, macStackRegion, BitVec.sub_sub]
    rfl
  have statePtr := (label.statePointer prepared).trans (facts.state.trans tailStack)
  have sourcePtr := (label.secondArgument prepared).trans (facts.pointer.trans buffer)
  have controlPtr : called.readReg64 .x2 = macFullControl call := by
    rw [label.gpr prepared 2#5 (by decide), facts.control, tailStack]
    rfl
  have callCount : blocksInputCount called = 16 := by
    unfold blocksInputCount blocksCountWord
    rw [label.gpr prepared 2#5 (by decide), label.memory]
    change (blocksCountWord prepared).toNat = _
    rw [facts.length]
    rfl
  have marker : blocksPadWord called = BitVec.ofNat 64 false.toNat := by
    unfold blocksPadWord
    rw [label.gpr prepared 2#5 (by decide), label.memory]
    exact facts.padding
  have atCall : prepared.pc = LinkedRoutine.authenticate.address base + 176#64 := by
    rw [facts.pc, tailPC, BitVec.add_assoc]
    rfl
  have afterWord (i : Nat) (hi : i < 8) :
      called.mem.read64 (called.readReg64 .x0 + BitVec.ofNat 64 (8 * i)) =
        full.mem.read64 (macWorkspace call.cpu + BitVec.ofNat 64 (8 * i)) := by
    rw [label.memory, statePtr]
    apply read64_eq_of_cells
    intro j
    rw [facts.frame _ ?_, memory]
    rw [buffer, macTailBuffer, BitVec.add_assoc, ← BitVec.ofNat_add]
    have jBound := j.isLt
    have delta : (macWorkspace call.cpu + BitVec.ofNat 64 (8 * i + j.val) -
        (macWorkspace call.cpu + 64#64)) = BitVec.ofNat 64 (8 * i + j.val) - 64#64 := sub_common_base _ _ _
    rw [delta, BitVec.toNat_sub]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * i + j.val < 2 ^ 64)]
    change 32 ≤ (2 ^ 64 - 64 + (8 * i + j.val)) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have acc : stateAccumulator called.mem (called.readReg64 .x0) = stateAccumulator full.mem (macWorkspace call.cpu) := by
    unfold stateAccumulator
    have a0 := afterWord 0 (by decide)
    simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at a0
    rw [a0, show called.mem.read64 (called.readReg64 .x0 + 8#64) = _ from afterWord 1 (by decide),
      show called.mem.read64 (called.readReg64 .x0 + 16#64) = _ from afterWord 2 (by decide)]
  have keyWord (i : Nat) (lo : 3 ≤ i) (hi : i < 8) : limb called i = initWord (macKeyWords call) i := by
    unfold limb
    rw [afterWord i hi]
    rw [← initStateMemory_limb (frameMem call.cpu 96#64) (macWorkspace call.cpu) (macKeyWords call) i hi]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have jBound := j.isLt
    refine (state.frame _ ?_ ?_).trans (macFull_workspace_frame call _ (by omega))
    · rw [workspace_base, BitVec.add_assoc, ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  have entry : BlocksEntry called false := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, marker, by rw [acc]; exact state.reduced,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [label.memory, statePtr, workspace_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact beforeCall.keeps_read _ _ (call.stack_canRead _ _ (by omega))
    · intro i hi
      rw [label.memory, statePtr, workspace_base, BitVec.add_assoc, ← BitVec.ofNat_add, beforeCall.keeps_write]
      exact call.stack_canWrite _ _ (by omega)
    · rw [label.memory, controlPtr, mac_control_base]
      exact beforeCall.keeps_read _ _ (call.stack_canRead 96 8 (by decide))
    · rw [label.memory, controlPtr, mac_control_base, BitVec.add_assoc]
      exact beforeCall.keeps_read _ _ (call.stack_canRead 104 8 (by decide))
    · change (stackFloor called).toNat % 16 = 0
      rw [scratch]; exact stack_floor_aligned call
    · rw [keyWord 3 (by decide) (by decide)]; exact clampLow_lt _
    · rw [keyWord 4 (by decide) (by decide)]; exact clampHigh_lt _
    · rw [keyWord 4 (by decide) (by decide)]; exact clampHigh_divisible _
    · rw [keyWord 5 (by decide) (by decide), keyWord 4 (by decide) (by decide)]
      exact clampHigh_scaled _
    · intro i w hi
      rw [scratch, label.memory]
      exact beforeCall.keeps_read _ _ (call.stack_canRead i w (by omega))
    · intro i w hi
      rw [scratch, label.memory, beforeCall.keeps_write]
      exact call.stack_canWrite i w (by omega)
    · intro i w hi
      rw [callCount] at hi
      rw [sourcePtr, tail_buffer_base, label.memory, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact beforeCall.keeps_read _ _ (call.stack_canRead _ _ (by omega))
    · intro i hi
      rw [callCount] at hi
      rw [sourcePtr, tail_buffer_base, scratch, BitVec.add_assoc, ← BitVec.ofNat_add, address_delta,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · intro i hi
      rw [statePtr, workspace_base, scratch, BitVec.add_assoc, ← BitVec.ofNat_add, address_delta,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  have site : CallReady base label prepared := ⟨atCall, facts.live.trans live,
    beforeCall.keeps_code _ (call.code .authenticate (by simp [macRoutines])),
    beforeCall.keeps_code _ (call.code .absorb (by simp [macRoutines]))⟩
  obtain ⟨out, last, tailRun, tailCost, result, body⟩ := blocks_call label prepared site rfl false entry
  have tailData : messageAt called.mem (called.readReg64 .x1) (blocksInputCount called) = macTail (macRemainder call) := by
    rw [label.memory, label.secondArgument, facts.pointer, callCount, facts.buffer, tailMessage]
  have actual := result.exactAccumulator
  change stateAccumulator out.mem (called.readReg64 .x0) = _ at actual
  rw [acc, keyWord 3 (by decide) (by decide), keyWord 4 (by decide) (by decide), tailData, statePtr,
    nativeAbsorb_macTail _ _ _ _ tailShort, state.accumulator] at actual
  have finalAcc : stateAccumulator out.mem (macWorkspace call.cpu) =
      macAccumulator (macLow call) (macHigh call) call.message.bytes := by
    unfold macAccumulator
    change _ = if (macRemainder call).size = 0 then _ else _
    rw [if_neg empty]
    exact actual
  refine ⟨out, (first ++ branch ++ second) ++ last, beforeCall.append tailRun.replay, ?_,
    ⟨tailRun.returns, tailRun.replay.final_running, tailRun.sp.trans (facts.sp.trans tailStack),
      (tailRun.keeps_gpr ⟨3, by decide⟩ (by decide)).trans (facts.tag.trans tailTag),
      finalAcc, ?_, ?_⟩, ?_⟩
  · rw [List.length_append, List.length_append, List.length_append, branchLen, prepCost, tailBytes]
    change last.length ≤ 90 * blocksInputCount called + 13 at tailCost
    rw [callCount] at tailCost
    omega
  · exact statePtr ▸ result.reduced
  · intro p outsideScratch outsideState outsideBuffer
    rw [result.frame p (by rwa [scratch]) (by rwa [statePtr]), label.memory,
      facts.frame p (by rwa [buffer]), memory]
    exact state.frame p outsideScratch outsideState
  · have helper : HelperTrace base .macTail (tailArgs base call.traceInput) last :=
      body.blocks_trace site rfl (facts.sp.trans tailStack) (facts.state.trans tailStack)
        (facts.pointer.trans buffer) callCount controlPtr
    have preparedTrace : second = tailPreparationEvents call.traceInput := by
      rw [prepTrace, tailPC, tailStack, inputAddr, tailBytes, remainder]
      rfl
    refine ⟨initEvents, fullEvents, second ++ last, initTrace, fullTrace, ?_, ?_⟩
    · unfold MacTailTrace
      have nonempty : call.traceInput.tailLength ≠ 0 := by rw [← show rest = call.traceInput.tailLength from remainder]; exact empty
      rw [if_neg nonempty]
      exact ⟨last, helper, by rw [preparedTrace]⟩
    · simp only [firstTrace, guardTrace, List.append_assoc]

end Crypto.Poly1305.ARM64
