import Proofs.AES128GCMAD.ARMCalls
import Proofs.AES128CTR.ARM64TraceFrames
import Proofs.Poly1305.ARM64AeadTraceFragments

namespace Crypto.AES128GCMAD.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (ctrFrameEnterEvents ctr_frame_enter_events)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append enteredState frameMem read64_eq_of_cells writeWords_canRead writeWords_outside)
open Crypto.Poly1305.ARM64 (Replay routineImage branchEvent callerEnter enter_caller nextEvent reserveLocals run_append stepEvents traceReads)
open Crypto.AES128GCMAE.ARM64 (Addr entryCapacity entryCount)

def sealedHeaderEvents (pc sp src : Addr) : List InstructionObservation :=
  stepEvents pc sp [[], [], [], [], [], [], traceReads src [16#64]]

def capacityHeaderEvents (pc sp dst : Addr) : List InstructionObservation :=
  stepEvents pc sp [[], traceReads dst [0#64]]

def compareEvents (pc sp next : Addr) : List InstructionObservation :=
  [nextEvent pc sp, branchEvent (pc + 4#64) sp next]

set_option maxRecDepth 8500 in
set_option maxHeartbeats 2500000 in
private theorem sealed_header_trace (s : State) (readable : s.mem.canRead (s.readReg64 .x2 + 16#64) 8 = true) :
    decodedEvents inputHeader s = sealedHeaderEvents s.pc s.sp (s.readReg64 .x2) := by
  change decodedEvents [.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
    .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0, .logicalShift .W64 .ORR .x21 .xzr .x2 .LSL 0,
    .logicalShift .W64 .ORR .x22 .xzr .x3 .LSL 0, .logicalShift .W64 .ORR .x23 .xzr .x4 .LSL 0,
    .moveWide .W64 .MOVZ .x0 3#16 0, .ldr .W64 .X64 false .x24 (.Offset .x21 16)] s = _
  simp only [Reg.x2] at readable
  simp (config := {decide := true}) [sealedHeaderEvents, decodedEvents, stepEvents,
    nextEvent, traceReads, instructionObservation, dataAccesses, execInstWithSvc, execLdr, execMoveWide,
    evalLogical, State.readReg, State.writeReg, shiftVal, shift64, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.readSized, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4,
    Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23, Reg.x24, readable, BitVec.add_assoc]

private theorem capacity_header_trace (s : State) (readable : s.mem.canRead (s.readReg64 .x23) 8 = true) :
    decodedEvents outputHeader s = capacityHeaderEvents s.pc s.sp (s.readReg64 .x23) := by
  simp only [Reg.x23] at readable
  simp (config := {decide := true}) [capacityHeaderEvents, outputHeader, decodedEvents, stepEvents, nextEvent,
    traceReads, instructionObservation, dataAccesses, execInstWithSvc, execLdr, execMoveWide, State.writeReg,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
    Reg.x0, Reg.x9, Reg.x23, readable, BitVec.add_assoc]

private theorem compare_trace (s : State) (comparison : Instr) (off : Addr)
    (plain : dataAccesses comparison s = []) (next : (execute comparison s).pc = s.pc + 4#64)
    (stack : (execute comparison s).sp = s.sp) :
    decodedEvents [comparison, .bCond .CC off] s =
      compareEvents s.pc s.sp (runDecoded [comparison, .bCond .CC off] s).pc := by
  let compared := execute comparison s
  have keep (t : State) : (execute (.bCond .CC off) t).sp = t.sp := by
    simp only [execute, execInstWithSvc]
    split <;> rfl
  change [InstructionObservation.mk s.pc compared.pc s.sp compared.sp (dataAccesses comparison s),
    InstructionObservation.mk compared.pc (execute (.bCond .CC off) compared).pc compared.sp
      (execute (.bCond .CC off) compared).sp []] = _
  rw [keep, plain, next, stack]
  rfl

private theorem sealed_length_trace (s : State) : decodedEvents inputLengthCheck s =
    compareEvents s.pc s.sp (runDecoded inputLengthCheck s).pc := by
  unfold inputLengthCheck
  apply compare_trace <;> rfl

private theorem capacity_trace (s : State) : decodedEvents capacityCheck s =
    compareEvents s.pc s.sp (runDecoded capacityCheck s).pc := by
  unfold capacityCheck
  apply compare_trace <;> rfl

private theorem output_count_trace (s : State) : decodedEvents outputCountCheck s =
    compareEvents s.pc s.sp (runDecoded outputCountCheck s).pc := by
  unfold outputCountCheck
  apply compare_trace <;> rfl

def guardVisit (pc stack sealed output : Addr) (count capacity : Nat) : List InstructionObservation :=
  let sp := stack - 96#64 - 816#64
  let entrance := (ctrFrameEnterEvents pc stack locals ++ sealedHeaderEvents (pc + 0x20#64) sp sealed) ++
    compareEvents (pc + 0x3c#64) sp (if count < 16 then pc + 0x188#64 else pc + 0x44#64)
  entrance ++ if count < 16 then [] else
    (capacityHeaderEvents (pc + 0x44#64) sp output ++
      compareEvents (pc + 0x4c#64) sp (if capacity < 24 then pc + 0x188#64 else pc + 0x54#64)) ++
      if capacity < 24 then [] else compareEvents (pc + 0x54#64) sp
        (if capacity < 24 + (count - 16) then pc + 0x188#64 else pc + 0x5c#64)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4200000 in
theorem guard_visit (s : State) (access : OpenEntryAccess s) :
    decodedEvents (guardCode s) s = guardVisit s.pc s.sp (s.readReg64 .x2) (s.readReg64 .x4)
      (entryCount s).toNat (entryCapacity s).toNat := by
  let entered := reserveLocals (enteredState s 96#64) locals
  let args := runDecoded inputHeader entered
  let lengthChecked := runDecoded inputLengthCheck args
  let output := runDecoded outputHeader lengthChecked
  let reduced := runDecoded capacityCheck output
  let guardPrefix := callerEnter locals ++ inputHeader ++ inputLengthCheck
  let middle := outputHeader ++ capacityCheck
  let sp := s.sp - 96#64 - 816#64
  have prologue : runDecoded (callerEnter locals) s = entered :=
    enter_caller s locals access.aligned access.frameAligned access.frameWrite
  have enteredPC : entered.pc = s.pc + 0x20#64 := by change s.pc + 28#64 + 4#64 = _; rw [BitVec.add_assoc]; rfl
  have input : entered.mem.canRead (entered.readReg64 .x2 + 16#64) 8 = true := by
    exact writeWords_canRead _ _ _ _ _ _ access.inputRead
  have inputValue : entered.mem.read64 (entered.readReg64 .x2 + 16#64) = entryCount s := by
    exact read64_eq_of_cells _ (fun i => writeWords_outside _ _ _ _ _ (access.inputOutsideFrame i))
  have outputValue : entered.mem.read64 (s.readReg64 .x4) = entryCapacity s := by
    exact read64_eq_of_cells _ (fun i => writeWords_outside _ _ _ _ _ (access.outputOutsideFrame i))
  obtain ⟨_, _, _, _, argDst, _, argCount, argSP, argMem, argPC, _⟩ := input_header_effect entered input
  obtain ⟨lengthPC, lengthMem, lengthSP, _, lengthCount⟩ := sealed_length_effect args
  have lengthAt : args.pc = s.pc + 0x3c#64 := by rw [argPC, enteredPC, BitVec.add_assoc]; rfl
  have count : args.readReg64 .x24 = entryCount s := argCount.trans inputValue
  have lengthResult : lengthChecked.pc = if (entryCount s).toNat < 16 then s.pc + 0x188#64 else s.pc + 0x44#64 := by
    rw [lengthPC, count, lengthAt]
    split <;> simp [BitVec.add_assoc]
  have runPrefix : runDecoded guardPrefix s = lengthChecked := by simp only [guardPrefix, run_append, prologue, lengthChecked, args]
  have prefixTrace : decodedEvents guardPrefix s =
      (ctrFrameEnterEvents s.pc s.sp locals ++ sealedHeaderEvents (s.pc + 0x20#64) sp (s.readReg64 .x2)) ++
      compareEvents (s.pc + 0x3c#64) sp lengthChecked.pc := by
    simp only [guardPrefix, decodedEvents_append, prologue, lengthChecked, args,
      ctr_frame_enter_events _ _ access.aligned access.frameAligned access.frameWrite,
      sealed_header_trace entered input, sealed_length_trace, lengthAt, enteredPC, argSP, List.append_assoc]
    rfl
  have thirdPC : entered.pc + 36#64 = s.pc + 0x44#64 := by rw [enteredPC, BitVec.add_assoc]; rfl
  unfold guardCode guardVisit
  rw [prologue]
  dsimp only
  change decodedEvents (guardPrefix ++ (if lengthChecked.pc = entered.pc + 36#64 then _ else [])) s = _
  by_cases truncated : (entryCount s).toNat < 16
  · have skip : lengthChecked.pc ≠ entered.pc + 36#64 := by
      rw [lengthResult, if_pos truncated, thirdPC]
      exact fun bad => (by decide : 0x188#64 ≠ 0x44#64) ((BitVec.add_right_inj s.pc).mp bad)
    rw [if_neg skip, List.append_nil, prefixTrace, lengthResult]
    simp only [if_pos truncated, List.append_nil, sp]
  · have advance : lengthChecked.pc = entered.pc + 36#64 := by rw [lengthResult, if_neg truncated, thirdPC]
    have lengthEnd : lengthChecked.pc = s.pc + 0x44#64 := advance.trans thirdPC
    have destination : lengthChecked.readReg64 .x23 = s.readReg64 .x4 :=
      (sealed_length_check_keeps args .x23 (by decide)).trans argDst
    have memory : lengthChecked.mem = entered.mem := lengthMem.trans argMem
    have readable : lengthChecked.mem.canRead (lengthChecked.readReg64 .x23) 8 = true := by
      rw [memory, destination]
      exact writeWords_canRead _ _ _ _ _ _ access.outputRead
    obtain ⟨_, capacityWord, outputCount, outputSP, _, outputPC, _⟩ := output_header_effect lengthChecked readable
    have capacity : output.readReg64 .x9 = entryCapacity s := by rw [capacityWord, memory, destination]; exact outputValue
    have checkAt : output.pc = s.pc + 0x4c#64 := by rw [outputPC, lengthEnd, BitVec.add_assoc]; rfl
    have stepCount : (output.readReg64 .x24).toNat = (entryCount s).toNat - 16 := by
      rw [outputCount, lengthCount, count, BitVec.toNat_sub_of_le (Nat.le_of_not_gt truncated)]
      rfl
    obtain ⟨cond, _, reducedSP, _, remainder⟩ := capacity_effect output
    have capResult : reduced.pc = if (entryCapacity s).toNat < 24 then s.pc + 0x188#64 else s.pc + 0x54#64 := by
      rw [cond, capacity, checkAt]
      split <;> simp [BitVec.add_assoc]
    have middleRun : runDecoded middle lengthChecked = reduced := by simp only [middle, reduced, output, run_append]
    have stageStack : lengthChecked.sp = sp := lengthSP.trans argSP
    have midTrace : decodedEvents middle lengthChecked =
        capacityHeaderEvents (s.pc + 0x44#64) sp (s.readReg64 .x4) ++ compareEvents (s.pc + 0x4c#64) sp reduced.pc := by
      simp only [middle, decodedEvents_append, capacity_header_trace lengthChecked readable, capacity_trace,
        lengthEnd, destination, checkAt, outputSP, stageStack, reduced, output]
    rw [if_pos advance, decodedEvents_append, runPrefix, prefixTrace, lengthResult]
    simp only [if_neg truncated]
    change _ ++ decodedEvents (middle ++ (if reduced.pc = output.pc + 8#64 then _ else [])) lengthChecked = _
    rw [decodedEvents_append, middleRun, midTrace]
    by_cases headerless : (entryCapacity s).toNat < 24
    · have skip : reduced.pc ≠ output.pc + 8#64 := by
        rw [capResult, if_pos headerless, checkAt, BitVec.add_assoc]
        exact fun bad => (by decide : 0x188#64 ≠ 0x54#64) ((BitVec.add_right_inj s.pc).mp bad)
      rw [if_neg skip, capResult]
      simp only [if_pos headerless, decodedEvents, List.append_nil, sp]
    · have advanceCount : reduced.pc = output.pc + 8#64 := by
        rw [capResult, if_neg headerless, checkAt, BitVec.add_assoc]
        rfl
      have nextAt : reduced.pc = s.pc + 0x54#64 := by rw [capResult, if_neg headerless]
      have countPublic : (reduced.readReg64 .x24).toNat = (entryCount s).toNat - 16 :=
        (congrArg BitVec.toNat (capacity_check_keeps output .x24 (by decide))).trans stepCount
      have remaining : (reduced.readReg64 .x9).toNat = (entryCapacity s).toNat - 24 := by
        rw [remainder, capacity, BitVec.toNat_sub_of_le (Nat.le_of_not_gt headerless)]
        rfl
      have branchTest : (reduced.readReg64 .x9).toNat < (reduced.readReg64 .x24).toNat ↔
          (entryCapacity s).toNat < 24 + ((entryCount s).toNat - 16) := by rw [remaining, countPublic]; omega
      have final : (runDecoded outputCountCheck reduced).pc =
          if (entryCapacity s).toNat < 24 + ((entryCount s).toNat - 16) then s.pc + 0x188#64 else s.pc + 0x5c#64 := by
        by_cases short : (entryCapacity s).toNat < 24 + ((entryCount s).toNat - 16)
        · simp only [(output_count_effect reduced).1, if_pos (branchTest.mpr short), if_pos short, nextAt,
            BitVec.add_assoc, BitVec.reduceAdd]
        · simp only [(output_count_effect reduced).1, if_neg (fun h => short (branchTest.mp h)), if_neg short, nextAt,
            BitVec.add_assoc, BitVec.reduceAdd]
      have reducedStack : reduced.sp = sp := reducedSP.trans (outputSP.trans stageStack)
      rw [if_pos advanceCount, output_count_trace, nextAt, final, reducedStack]
      simp only [if_neg headerless, sp]

def entryVisit {base : Addr} (call : Invocation base) : List InstructionObservation :=
  guardVisit base call.cpu.sp (call.cpu.readReg64 .x2) (call.cpu.readReg64 .x4)
    call.sealed.bytes.size (entryCapacity call.cpu).toNat

theorem entry_visit_bounded {base : Addr} (call : Invocation base) : (entryVisit call).length ≤ 23 := by
  unfold entryVisit guardVisit
  by_cases shortened : call.sealed.bytes.size < 16
  · simp only [if_pos shortened, List.append_nil]
    change 17 ≤ 23
    decide +kernel
  · simp only [if_neg shortened]
    by_cases shortHeader : (entryCapacity call.cpu).toNat < 24
    · simp only [if_pos shortHeader, List.append_nil]
      change 21 ≤ 23
      decide +kernel
    · simp only [if_neg shortHeader]
      change 23 ≤ 23
      decide +kernel

theorem entry_visit_public {base : Addr} {a b : Invocation base} (same : SamePublic a b) : entryVisit a = entryVisit b := by
  unfold entryVisit
  rw [same.stack, same.registers .x2 (by simp), same.registers .x4 (by simp), same.sealedCount, same.capacity]

theorem guard_replay_observed {base : Addr} (call : Invocation base) :
    Replay (routineImage instructions base) call.cpu (guardCode call.cpu) (entryVisit call) (prologueAndGuards call.cpu) := by
  obtain ⟨events, path⟩ := guard_replay base call.cpu (entry_access call) call.pc call.live call.images.wrapper
  have obs := path.decoded_events
  rw [guard_visit call.cpu (entry_access call), call.pc, input_count call] at obs
  rw [show events = entryVisit call from obs] at path
  exact path

end Crypto.AES128GCMAD.ARM64
