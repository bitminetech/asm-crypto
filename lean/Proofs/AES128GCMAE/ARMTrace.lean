import Proofs.AES128CTR.ARM64TraceFrames
import Proofs.AES128GCMAE.ARMReplay
import Proofs.Poly1305.ARM64AeadTraceFragments

namespace Crypto.AES128GCMAE.ARM64

open Crypto.AES128CTR.ARM64 (ctrFrameEnterEvents ctrFrameLeaveEvents ctr_frame_enter_events ctr_frame_leave_events)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append enteredState frameMem
  read64_eq_of_cells writeWords_canRead writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay branchEvent callerEnter callerLeave enter_caller macMove nextEvent reserveLocals
  routineImage run_append stepEvents traceReads)

def argumentEvents (pc sp input output : BitVec 64) : List InstructionObservation :=
  stepEvents pc sp [[], [], [], [], [], [], traceReads input [16#64], traceReads output [0#64]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem argument_events (s : Arm64.State)
    (input : s.mem.canRead (s.readReg64 .x2 + 16#64) 8 = true)
    (output : s.mem.canRead (s.readReg64 .x4) 8 = true) :
    decodedEvents entryArguments s = argumentEvents s.pc s.sp (s.readReg64 .x2) (s.readReg64 .x4) := by
  change decodedEvents [macMove .x19 .x0, macMove .x20 .x1, macMove .x21 .x2, macMove .x22 .x3, macMove .x23 .x4,
    .moveWide .W64 .MOVZ .x0 1#16 0, .ldr .W64 .X64 false .x24 (.Offset .x21 16),
    .ldr .W64 .X64 false .x9 (.Offset .x23 0)] s = _
  simp only [Arm64.Reg.x2, Arm64.Reg.x4] at input output
  simp (config := {decide := true}) [decodedEvents, argumentEvents, stepEvents, nextEvent, traceReads, macMove,
    instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execMoveWide,
    Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.Memory.readSized, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x9,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24,
    input, output, BitVec.add_assoc]

private theorem branch_keeps_stack (s : Arm64.State) (offset : BitVec 64) :
    (execute (.bCond .CC offset) s).sp = s.sp := by
  simp only [execute, Arm64.execInstWithSvc]
  split <;> rfl

private theorem compare_pair_events (s : Arm64.State) (comparison : Arm64.Instr) (offset : BitVec 64)
    (plain : dataAccesses comparison s = []) (next : (execute comparison s).pc = s.pc + 4#64)
    (stack : (execute comparison s).sp = s.sp) :
    decodedEvents [comparison, .bCond .CC offset] s =
      [nextEvent s.pc s.sp, branchEvent (s.pc + 4#64) s.sp (runDecoded [comparison, .bCond .CC offset] s).pc] := by
  let flags := execute comparison s
  change [InstructionObservation.mk s.pc flags.pc s.sp flags.sp (dataAccesses comparison s),
    InstructionObservation.mk flags.pc (execute (.bCond .CC offset) flags).pc flags.sp
      (execute (.bCond .CC offset) flags).sp []] = _
  rw [plain, branch_keeps_stack, next, stack]
  rfl

theorem capacity_pair_events (s : Arm64.State) :
    decodedEvents capacityCheck s = [nextEvent s.pc s.sp,
      branchEvent (s.pc + 4#64) s.sp (runDecoded capacityCheck s).pc] := by
  unfold capacityCheck
  apply compare_pair_events
  all_goals rfl

theorem count_pair_events (s : Arm64.State) :
    decodedEvents countCheck s = [nextEvent s.pc s.sp,
      branchEvent (s.pc + 4#64) s.sp (runDecoded countCheck s).pc] := by
  unfold countCheck
  apply compare_pair_events
  all_goals rfl

def guardEvents (pc sp : BitVec 64) (capacity count : Nat) : List InstructionObservation :=
  let first := [nextEvent (pc + 0x40#64) sp, branchEvent (pc + 0x44#64) sp
    (if capacity < 40 then pc + 0x16c#64 else pc + 0x48#64)]
  first ++ if capacity < 40 then [] else
    [nextEvent (pc + 0x48#64) sp, branchEvent (pc + 0x4c#64) sp
      (if capacity < 40 + count then pc + 0x16c#64 else pc + 0x50#64)]

def capacityEvents (pc sp src dst : BitVec 64) (capacity count : Nat) : List InstructionObservation :=
  let workspace := sp - 96#64 - 816#64
  (ctrFrameEnterEvents pc sp locals ++ argumentEvents (pc + 32#64) workspace src dst) ++
    guardEvents pc workspace capacity count

set_option maxRecDepth 8192 in
theorem capacity_events (s : Arm64.State) (access : RejectionAccess s) :
    (decodedEvents (capacityPath (decide ((entryCapacity s).toNat < 40))) s =
      capacityEvents s.pc s.sp (s.readReg64 .x2) (s.readReg64 .x4) (entryCapacity s).toNat (entryCount s).toNat) ∧
    (capacityBranch s).mem = frameMem s 96#64 ∧
    (capacityBranch s).sp = s.sp - 96#64 - 816#64 := by
  let entered := reserveLocals (enteredState s 96#64) locals
  let args := runDecoded entryArguments entered
  let first := runDecoded capacityCheck args
  have beg := enter_caller s locals access.aligned access.frameAligned access.frameWrite
  have frame : entered.mem = frameMem s 96#64 := rfl
  have source : entered.readReg64 .x2 = s.readReg64 .x2 := rfl
  have target : entered.readReg64 .x4 = s.readReg64 .x4 := rfl
  have inputRead : entered.mem.canRead (entered.readReg64 .x2 + 16#64) 8 = true := by
    rw [frame, source]
    exact writeWords_canRead _ _ _ _ _ _ access.inputRead
  have outputRead : entered.mem.canRead (entered.readReg64 .x4) 8 = true := by
    rw [frame, target]
    exact writeWords_canRead _ _ _ _ _ _ access.outputRead
  have cap : entryCapacity entered = entryCapacity s := by
    unfold entryCapacity
    rw [frame, target]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (access.outputOutsideFrame j))
  have count : entryCount entered = entryCount s := by
    unfold entryCount
    rw [frame, source]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (access.inputOutsideFrame j))
  have beginPC : entered.pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = _
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  obtain ⟨_, _, _, _, _, _, capacity, _, argSP, _, argPC, _⟩ := entry_arguments_effect entered inputRead outputRead
  obtain ⟨firstPC, _, firstSP, _, _, _, _⟩ := capacity_result args
  have atGuard : args.pc = s.pc + 0x40#64 := by
    rw [argPC, beginPC, BitVec.add_assoc]
    rfl
  have atFirst : first.pc = if (entryCapacity s).toNat < 40 then s.pc + 0x16c#64 else s.pc + 0x48#64 := by
    rw [firstPC, capacity, cap, atGuard]
    by_cases under : (entryCapacity s).toNat < 40 <;> simp [under, BitVec.add_assoc]
  have stack : entered.sp = s.sp - 96#64 - 816#64 := rfl
  obtain ⟨result, _, guardMem, guardSP, _⟩ := entry_capacity_effect entered inputRead outputRead
  have takenRoute : capacityBranch s = runGuard args := by
    unfold capacityBranch args
    rw [beg]
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · rw [takenRoute, guardMem]
    exact frame
  · rw [takenRoute, guardSP]
    exact stack
  have atPrefix : runDecoded rejectPrefix s = first := by
    unfold rejectPrefix entryPrefix first args
    simp only [run_append, beg, entered]
  have prefixObs : decodedEvents rejectPrefix s =
      (ctrFrameEnterEvents s.pc s.sp locals ++
        argumentEvents (s.pc + 32#64) (s.sp - 96#64 - 816#64) (s.readReg64 .x2) (s.readReg64 .x4)) ++
      [nextEvent (s.pc + 0x40#64) (s.sp - 96#64 - 816#64),
       branchEvent (s.pc + 0x44#64) (s.sp - 96#64 - 816#64) first.pc] := by
    unfold rejectPrefix entryPrefix
    rw [decodedEvents_append, decodedEvents_append, run_append, beg,
      ctr_frame_enter_events _ _ access.aligned access.frameAligned access.frameWrite, argument_events entered inputRead outputRead,
      capacity_pair_events, beginPC, source, target]
    change _ ++ [nextEvent args.pc args.sp, branchEvent (args.pc + 4#64) args.sp first.pc] = _
    rw [atGuard, argSP, stack, BitVec.add_assoc]
    rfl
  unfold capacityPath capacityEvents guardEvents
  by_cases under : (entryCapacity s).toNat < 40
  · simp only [under, decide_true, if_true, List.append_nil]
    rw [prefixObs, atFirst, if_pos under]
  · simp only [under, decide_false, Bool.false_eq_true, if_false]
    rw [decodedEvents_append, prefixObs, atPrefix, count_pair_events]
    have nextPC : first.pc = s.pc + 0x48#64 := by rw [atFirst, if_neg under]
    have fall : args.pc + 8#64 = s.pc + 0x48#64 := by rw [atGuard, BitVec.add_assoc]; rfl
    have taken : (runDecoded countCheck first).pc = (runGuard args).pc := by
      unfold runGuard
      change (runDecoded countCheck first).pc =
        (if first.pc = args.pc + 8#64 then runDecoded countCheck first else first).pc
      rw [if_pos (nextPC.trans fall.symm)]
    have ending : (runDecoded countCheck first).pc =
        if (entryCapacity s).toNat < 40 + (entryCount s).toNat then s.pc + 0x16c#64 else s.pc + 0x50#64 := by
      rw [taken, show (runGuard args).pc = _ from result, cap, count, beginPC]
      by_cases short : (entryCapacity s).toNat < 40 + (entryCount s).toNat <;> simp [short, BitVec.add_assoc]
    rw [nextPC, firstSP, argSP, stack, ending, BitVec.add_assoc, List.append_assoc]
    rfl

private theorem replay_final_state {image : Arm64.Program} {s out : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (run : Replay image s code events out) : runDecoded code s = out := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => exact ih

def rejectionEvents (pc sp link src dst : BitVec 64) (capacity count : Nat) : List InstructionObservation :=
  capacityEvents pc sp src dst capacity count ++ ctrFrameLeaveEvents (pc + 0x16c#64) (sp - 96#64 - 816#64) link locals

set_option maxRecDepth 8192 in
theorem rejection_public_trace (base : BitVec 64) (s : Arm64.State) (access : RejectionAccess s)
    (short : (entryCapacity s).toNat < 40 + (entryCount s).toNat)
    (pc : s.pc = base) (live : s.status = .Running) (loaded : ((routineImage instructions) base).CodeLoaded s.mem) :
    let events := rejectionEvents s.pc s.sp (s.readReg64 .lr) (s.readReg64 .x2) (s.readReg64 .x4)
      (entryCapacity s).toNat (entryCount s).toNat
    Replay ((routineImage instructions) base) s (rejectPath (decide ((entryCapacity s).toNat < 40))) events (rejectExecution s) := by
  let guard := capacityBranch s
  obtain ⟨_, capacity⟩ := capacity_replay base s access pc live loaded
  obtain ⟨events, run⟩ := rejection_replay base s access short pc live loaded
  obtain ⟨path, mem, stack⟩ := capacity_events s access
  have finishPC : guard.pc = s.pc + 0x16c#64 := (reject_execution_effect s access short).1
  have restoreSP : guard.sp + locals.zeroExtend 64 = savedFrame s := by
    change guard.sp + 816#64 = s.sp - 96#64
    rw [show guard.sp = _ from stack, BitVec.sub_add_cancel]
  have aligned : ((guard.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true := by
    rw [restoreSP, access.frameAligned]
    rfl
  have reads (i : Fin 12) :
      guard.mem.canRead (guard.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [restoreSP, show guard.mem = _ from mem]
    exact writeWords_canRead _ _ _ _ _ _ (access.frameRead i)
  have link : guard.mem.read64 (guard.sp + locals.zeroExtend 64 + 8#64) = s.readReg64 .lr := by
    rw [restoreSP, show guard.mem = _ from mem]
    exact writeWords_word _ _ _ 12 1 (by decide) (by decide)
  have trace := run.decoded_events
  rw [rejectPath, decodedEvents_append, path, replay_final_state capacity,
    ctr_frame_leave_events guard _ _ aligned reads link, finishPC, show guard.sp = _ from stack] at trace
  rw [trace] at run
  exact run

end Crypto.AES128GCMAE.ARM64
