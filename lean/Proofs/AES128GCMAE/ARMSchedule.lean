import Proofs.AES128GCMAE.ARMGeometry
import Proofs.AES128GCMAE.ARMFragments
import Proofs.AES128CTR.ARM64ExpandRegions
import Proofs.Poly1305.ARM64AeadTraceFragments

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.ChaCha20 (atByte)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage branchEvent stepEvents nextEvent)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside regionSlice_valid stackRegion_slice stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_outside decodedEvents)
open Crypto.AES128CTR.ARM64 (CtrRoutine ExpandCallRegions expandCallKeyRegion expandCallStackRegion expandDestinationRegion
  expand_call_access_of_regions expand_call_native_observed expand_call_ref executeExpandCall expandCallSlot subWordPlanes
  expandCallEntry expandCallLocals expand_call_entry_effect expandWorkRegion sboxStack outside_raw_expansion_of_workspace
  expandBudget expand_event_bound expandEvents ExpandCallAccess CtrCodeLoaded)
open Crypto.AES128CTR (blockInPlanes)
open Crypto.Reference (aes128Expand)

def prepareSchedule : List Instr := [move .x0 .x19, addOffset .x1 .sp 0#12]

set_option maxRecDepth 9000 in
theorem schedule_fragment : checkStraightLine (routineImage instructions) 0x50 prepareSchedule = true := by
  decide +kernel

private theorem prepared (s : State) :
    let out := runDecoded prepareSchedule s
    out.readReg64 .x0 = s.readReg64 .x19 ∧ out.readReg64 .x1 = s.sp ∧
      out.pc = s.pc + 8#64 ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  simp (config := {decide := true}) [prepareSchedule, move, addOffset, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, evalLogical, Crypto.ARM64.Imported.addWithCarry64_add, State.readReg,
    State.writeReg, shiftVal, shift64, Reg.x0, Reg.x1, Reg.x19, BitVec.add_assoc]

private theorem key_after_entry {base : Addr} (call : Invocation base) {s : State} (captured : Captured call.cpu s)
    (i : Fin 16) : s.mem.read8 (atByte (call.cpu.readReg64 .x0) i.val) = call.key[i].toBitVec := by
  let p := atByte (call.cpu.readReg64 .x0) i.val
  have inKey : (keyBuffer call.cpu).Contains p := caller_region_contains_offset _ call.keyAccess.valid _ i.isLt
  have saved : (stackRegion call.cpu.sp 96).Valid :=
    stackRegion_valid _ _ (by have := call.stackAvailable; omega)
  have subset (point : Addr) (inSave : (stackRegion call.cpu.sp 96).Contains point) : (callStack call.cpu).Contains point := by
    have eq : stackRegion call.cpu.sp 96 = regionSlice (callStack call.cpu) 1440 96 := by
      rw [callStack, stackRegion_slice _ _ _ _ (by decide)]
      rfl
    rw [eq] at inSave
    exact regionSlice_inside _ _ _ call.stackAccess.valid (by change 1440 + 96 ≤ 1536; decide) _ inSave
  have outside : 96 ≤ (p - (call.cpu.sp - 96#64)).toNat :=
    caller_outside_delta _ saved p (fun hit => call.separate p (.inl (subset p hit)) (.inl inKey))
  rw [captured.memory, ← call.keyEncoding i]
  apply read8_of_cell
  exact writeWords_outside _ _ _ _ _ outside

def scheduleCallee (s : State) : State :=
  execute CallSite.schedule.operation (runDecoded prepareSchedule s)

def scheduleSetupEvents (base stack : Addr) : List InstructionObservation :=
  (stepEvents (base + 0x50#64) stack [[], []]) ++
    [branchEvent (base + 0x58#64) stack (CtrRoutine.expand.address (aesBase base))]

structure ExpansionTrace {base : Addr} (call : Invocation base) (before : State) (events : List InstructionObservation) : Prop where
  pc : (scheduleCallee before).pc = CtrRoutine.expand.address (aesBase base)
  stack : (scheduleCallee before).sp = workspaceBase call.cpu
  live : (scheduleCallee before).status = .Running
  keyArg : (scheduleCallee before).readReg64 .x0 = call.cpu.readReg64 .x0
  destination : (scheduleCallee before).readReg64 .x1 = workspaceBase call.cpu
  returns : (scheduleCallee before).readReg64 .lr = base + 0x5c#64
  access : ExpandCallAccess (scheduleCallee before)
  keyBytes : ∀ i : Fin 16, (scheduleCallee before).mem.read8 (atByte ((scheduleCallee before).readReg64 .x0) i.val) = call.key[i].toBitVec
  image : CtrCodeLoaded (aesBase base) (scheduleCallee before).mem
  visit : events = scheduleSetupEvents base (workspaceBase call.cpu) ++ expandEvents (scheduleCallee before)

private theorem schedule_setup_observations (s : State) :
    decodedEvents prepareSchedule s = stepEvents s.pc s.sp [[], []] := by rfl

structure ScheduleReady {base : Addr} (call : Invocation base) (before out : State) : Prop where
  pc : out.pc = base + 0x5c#64
  stack : out.sp = workspaceBase call.cpu
  running : out.status = .Running
  saved : ∀ i : Fin 12, i.val ≠ 1 → out.readReg64 (savedRegister i.val) = before.readReg64 (savedRegister i.val)
  frame : ∀ p, ¬(stackRegion (workspaceBase call.cpu) 624).Contains p →
    ¬(⟨workspaceBase call.cpu, 704⟩ : Region).Contains p → out.mem.cells p = before.mem.cells p
  roundKeys : ∀ (round : Fin 11) (block : Fin 4),
    blockInPlanes (subWordPlanes out (workspaceBase call.cpu + (BitVec.ofNat 64 round.val <<< 6))) block =
      EthLib.Cryptography.Aes.roundKey (Nr := 10) (aes128Expand call.key) round.val (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3400000 in
theorem expand_from_captured {base : Addr} (call : Invocation base) {s : State} {startEvents : List InstructionObservation}
    (start : LinkedExecution (imageAt base) call.cpu startEvents s)
    (captured : Captured call.cpu s) (body : s.pc = base + 0x50#64) :
    ∃ events out, LinkedExecution (imageAt base) s events out ∧ ScheduleReady call s out ∧
      events.length ≤ 3 + expandBudget ∧ ExpansionTrace call s events := by
  let t := runDecoded prepareSchedule s
  let entered := execute CallSite.schedule.operation t
  let out := executeExpandCall entered
  obtain ⟨key, dst, next, memory, stack, status⟩ := prepared s
  have tLive : t.status = .Running := status.trans (captured.active.trans call.live)
  have tAt : t.pc = base + BitVec.ofNat 64 CallSite.schedule.offset := by
    rw [next, body, BitVec.add_assoc]
    rfl
  have loaded := call.images.kept start
  obtain ⟨setupEvents, setupReplay, setup⟩ := wrapper_fragment schedule_fragment body loaded tLive
  have callPath := CallSite.schedule.native tAt (loaded.kept setup) tLive
  have whole := start.append (setup.append callPath)
  obtain ⟨target, link, callMem, callSP, callLive⟩ := CallSite.schedule.target_state tAt
  have enteredKey : entered.readReg64 .x0 = call.cpu.readReg64 .x0 := key.trans captured.key
  have enteredDst : entered.readReg64 .x1 = workspaceBase call.cpu := dst.trans captured.stack
  have enteredStack : entered.sp = workspaceBase call.cpu := callSP.trans (stack.trans captured.stack)
  have enteredPC : entered.pc = CtrRoutine.expand.address (aesBase base) := target.trans (addresses_match base).1
  have enteredLive : entered.status = .Running := callLive.trans tLive
  have keyRegion : expandCallKeyRegion entered = keyBuffer call.cpu := by unfold expandCallKeyRegion keyBuffer; rw [enteredKey]
  have workspace : expandCallStackRegion entered = stackRegion (workspaceBase call.cpu) 624 := by
    unfold expandCallStackRegion
    rw [enteredStack]
  have schedule : expandDestinationRegion entered = ⟨workspaceBase call.cpu + BitVec.ofNat 64 0, 704⟩ := by
    unfold expandDestinationRegion
    rw [enteredDst, BitVec.add_zero]
  have inStack p (hit : (expandCallStackRegion entered).Contains p) : (callStack call.cpu).Contains p :=
    child_inside call 624 (by decide) p (workspace ▸ hit)
  have inSchedule p (hit : (expandDestinationRegion entered).Contains p) : (callStack call.cpu).Contains p :=
    slot_inside call 0 704 (by decide) p (schedule ▸ hit)
  have regions : ExpandCallRegions entered := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [enteredStack]; exact workspace_room call
    · rw [enteredStack]; exact workspace_aligned call
    · rw [keyRegion]; exact call.keyAccess.valid
    · rw [schedule]; exact slot_valid call 0 704 (by decide)
    · intro p hit
      exact call.separate p (.inl (inStack p hit.1)) (.inl (keyRegion ▸ hit.2))
    · rw [workspace, schedule]
      exact child_slot_disjoint call 624 0 704 (by decide) (by decide)
    · intro p hit
      exact read_of_run call whole (call.stackAccess.bytes p (inStack p hit))
    · intro p hit
      exact write_of_run call whole (call.stackAccess.writes p (inStack p hit))
    · intro p hit
      exact read_of_run call whole (call.keyAccess.bytes p (keyRegion ▸ hit))
    · intro p hit
      exact read_of_run call whole (call.stackAccess.bytes p (inSchedule p hit))
    · intro p hit
      exact write_of_run call whole (call.stackAccess.writes p (inSchedule p hit))
  have encoded (i : Fin 16) : entered.mem.read8 (atByte (entered.readReg64 .x0) i.val) = call.key[i].toBitVec := by
    rw [enteredKey, callMem, memory]
    exact key_after_entry call captured i
  have code := call.images.kept whole
  have access := expand_call_access_of_regions _ entered regions call.key encoded enteredPC enteredLive code.aes code.literals
  have expanded := aes_path (base := base) (expand_call_native_observed _ entered call.key access encoded enteredPC enteredLive code.aes)
  obtain ⟨roundKeys, returned, outSP, outStatus, saved, unchanged⟩ := expand_call_ref entered call.key access encoded
  have atNext : out.pc = base + 0x5c#64 := by
    rw [returned, link, tAt, BitVec.add_assoc]
    rfl
  refine ⟨_, out, (setup.append callPath).append expanded,
    ⟨atNext, outSP.trans enteredStack, outStatus.trans enteredLive, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i callerSave
    refine (saved i).trans ?_
    fin_cases i <;> first | rfl | exact (callerSave rfl).elim
  · intro p offChild offSchedule
    have childValid : (stackRegion (workspaceBase call.cpu) 624).Valid := stackRegion_valid _ _ (workspace_room call)
    have save : stackRegion entered.sp 96 = regionSlice (stackRegion (workspaceBase call.cpu) 624) 528 96 := by
      rw [enteredStack, stackRegion_slice _ _ _ _ (by decide)]
      rfl
    have saveValid : (stackRegion entered.sp 96).Valid := by
      rw [save]
      exact regionSlice_valid _ _ _ childValid (by change _ ≤ 624; decide)
    have saveAway : 96 ≤ (p - (entered.sp - 96#64)).toNat :=
      caller_outside_delta _ saveValid p (fun hit => offChild (regionSlice_inside _ _ _ childValid (by change _ ≤ 624; decide) p (save ▸ hit)))
    have innerSP : (expandCallEntry entered).sp = workspaceBase call.cpu - 336#64 := by
      rw [(expand_call_entry_effect entered access).2.1]
      change entered.sp - 96#64 - 240#64 = _
      rw [enteredStack, BitVec.sub_sub]
      rfl
    have workRegion : expandWorkRegion (expandCallEntry entered) = regionSlice (stackRegion (workspaceBase call.cpu) 624) 0 528 := by
      unfold expandWorkRegion sboxStack
      rw [innerSP, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
      rfl
    have workAway := outside_raw_expansion_of_workspace (expandCallEntry entered) p
      (by rw [workRegion]; exact regionSlice_valid _ _ _ childValid (by change _ ≤ 624; decide))
      (fun hit => offChild (regionSlice_inside _ _ _ childValid (by change _ ≤ 624; decide) p (workRegion ▸ hit)))
    have scheduleValid : (⟨workspaceBase call.cpu, 704⟩ : Region).Valid := by
      have valid := slot_valid call 0 704 (by decide)
      change (⟨workspaceBase call.cpu + 0#64, 704⟩ : Region).Valid at valid
      rwa [BitVec.add_zero] at valid
    have slotAway (round : Fin 11) : 64 ≤ (p - expandCallSlot entered round).toNat := by
      have offset : BitVec.ofNat 64 round.val <<< 6 = BitVec.ofNat 64 (64 * round.val) := by
        rw [BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm, BitVec.ofNat_mul]
        rfl
      rw [expandCallSlot, enteredDst, offset]
      have fits : 64 * round.val + 64 ≤ 704 := by have := round.isLt; omega
      let outer : Region := ⟨workspaceBase call.cpu, 704⟩
      exact caller_outside_delta (regionSlice outer (64 * round.val) 64)
        (regionSlice_valid outer _ _ scheduleValid fits) p (fun hit =>
          offSchedule (regionSlice_inside outer _ _ scheduleValid fits p hit))
    exact (unchanged p saveAway workAway slotAway).trans (congrArg (fun m : Arm64.Memory => m.cells p) (callMem.trans memory))
  · simpa only [expandCallSlot, enteredDst] using roundKeys
  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, setupReplay.event_count]
    exact Nat.add_le_add_left (expand_event_bound entered) 3
  · have returns : entered.readReg64 .lr = base + 0x5c#64 := by rw [link, tAt, BitVec.add_assoc]; rfl
    refine ⟨enteredPC, enteredStack, enteredLive, enteredKey, enteredDst, returns, access, encoded, code.aes, ?_⟩
    rw [setupReplay.decoded_events, schedule_setup_observations, body, captured.stack]
    have branch : instructionObservation CallSite.schedule.operation t =
        branchEvent (base + 0x58#64) (workspaceBase call.cpu) (CtrRoutine.expand.address (aesBase base)) := by
      change InstructionObservation.mk t.pc entered.pc t.sp entered.sp [] = _
      rw [tAt, enteredPC, stack.trans captured.stack, enteredStack]
      rfl
    rw [branch]
    rfl

end Crypto.AES128GCMAE.ARM64
