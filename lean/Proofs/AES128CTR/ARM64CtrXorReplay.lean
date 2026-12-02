import Proofs.AES128CTR.ARM64CTRExecution
import Proofs.AES128CTR.ARM64CtrBatchReplay
import Proofs.AES128CTR.ARM64TraceFrames

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append decodedEvents_length return_code restoreState)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine callerEnter callerLeave run_append stepEvents nextEvent
  reserveLocals releaseLocals enter_caller leave_caller)

def ctrXorEnterCode : List Arm64.Instr := (callerEnter ctrXorLocals ++ xorArguments) ++ loadCounterCode

set_option maxRecDepth 8192 in
theorem ctr_xor_replay_bound :
    checkStraightLine (routineImage ctrXorInstructions) 0 ctrXorEnterCode = true ∧
      checkStraightLine (routineImage ctrXorInstructions) 0xd8 (callerLeave ctrXorLocals) = true := by
  exact ⟨by decide +kernel, empty_xor_path_bound.2⟩

private theorem ctr_xor_entry_decoded (s : Arm64.State) : runDecoded ctrXorEnterCode s = ctrXorEntry s := by
  simp only [ctrXorEnterCode, run_append, ctrXorEntry]

attribute [local irreducible] runDecoded ctrXorEntry runCtrBatches

def ctrXorEvents (s : Arm64.State) : List InstructionObservation :=
  let start := ctrXorEntry s
  ((decodedEvents ctrXorEnterCode s ++ ctrBatchesEvents start (ctrBatches start)) ++
    decodedEvents [ctrExhausted] (entryBatches s)) ++ decodedEvents (callerLeave ctrXorLocals) (ctrXorExit s)

def ctrXorBudget (count : Nat) : Nat := 25 + (count + 63) / 64 * ctrIterationBudget

theorem ctr_xor_event_bound (s : Arm64.State) (access : CtrXorCallAccess s) :
    (ctrXorEvents s).length ≤ ctrXorBudget (s.readReg64 .x4).toNat := by
  have count := (ctr_xor_entry_effect s access.entry).2.2.2.2.1
  have inner := ctr_batches_event_bound (ctrXorEntry s) _ access.iteration
  have batches : ctrBatches (ctrXorEntry s) = ((s.readReg64 .x4).toNat + 63) / 64 := by unfold ctrBatches remaining; rw [count]
  rw [batches] at inner
  simp only [ctrXorEvents, List.length_append, decodedEvents_length, List.length_singleton]
  change 16 + (ctrBatchesEvents (ctrXorEntry s) (ctrBatches (ctrXorEntry s))).length + 1 + 8 ≤ _
  rw [show ∀ n : Nat, 16 + n + 1 + 8 = 25 + n by omega, batches]
  exact Nat.add_le_add_left inner 25

theorem ctr_xor_native_observed (base : BitVec 64) (s : Arm64.State) (access : CtrXorCallAccess s)
    (pc : s.pc = CtrRoutine.xor.address base) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (ctrXorEvents s) (executeCtrXor s) := by
  let start := ctrXorEntry s
  let cursor := entryBatches s
  let out := ctrXorExit s
  obtain ⟨_, _, _, _, _, _, _, _, status, entryPC⟩ := ctr_xor_entry_effect s access.entry
  have origin : s.pc = CtrRoutine.xor.address base + BitVec.ofNat 64 0 := pc.trans (BitVec.add_zero _).symm
  have ready : start.status = .Running := status.trans live
  have running : (runDecoded ctrXorEnterCode s).status = .Running := by rw [ctr_xor_entry_decoded]; exact ready
  have prep := native_observed_fragment (routine := .xor) ctr_xor_replay_bound.1 origin loaded running
  rw [ctr_xor_entry_decoded] at prep
  have atLoop : start.pc = CtrRoutine.xor.address base + 0x40#64 := entryPC.trans (congrArg (· + 0x40#64) pc)
  have work := ctr_batches_observed base start (ctrBatches start) access.iteration atLoop ready (prep.keeps_code loaded)
  have path := prep.append work
  obtain ⟨_, _, _, _, _, _, _, batchStatus, batchPC⟩ := ctr_batches_effect start (ctrBatches start) access.iteration
  have atGuard : cursor.pc = CtrRoutine.xor.address base + 0x40#64 := batchPC.trans atLoop
  obtain ⟨_, exitPC, _, exitStatus⟩ := ctr_loop_exhausted start access.iteration
  have exiting : out.status = .Running := exitStatus.trans ready
  have branch := native_observed_fragment (routine := .xor) ctr_batch_replay_bound.1 atGuard
    (path.keeps_code loaded) exiting
  have before := path.append branch
  have atReturn : out.pc = CtrRoutine.xor.address base + 0xd8#64 := by
    change out.pc = start.pc + 0x98#64 at exitPC
    rw [exitPC, atLoop, BitVec.add_assoc]
    rfl
  have done : (runDecoded (callerLeave ctrXorLocals) out).status = .Running :=
    (ctr_xor_call_registers s access).2.2.1.trans live
  have finish := native_observed_fragment (routine := .xor) ctr_xor_replay_bound.2 atReturn
    (before.keeps_code loaded) done
  exact before.append finish

theorem ctr_xor_native_replay (base : BitVec 64) (s : Arm64.State) (access : CtrXorCallAccess s)
    (pc : s.pc = CtrRoutine.xor.address base) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (executeCtrXor s) :=
  ⟨ctrXorEvents s, ctr_xor_native_observed base s access pc live loaded⟩

private theorem load_counter_events (s : Arm64.State)
    (first : s.mem.canRead (s.readReg64 .x1) 8 = true) (second : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true) :
    decodedEvents loadCounterCode s = stepEvents s.pc s.sp
      [[⟨false, s.readReg64 .x1, 8⟩, ⟨false, s.readReg64 .x1 + 8#64, 8⟩], [], []] := by
  simp (config := {decide := true}) [loadCounterCode, decodedEvents, instructionObservation, dataAccesses, stepEvents, nextEvent,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execDataProc1, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.readReg,
    Arm64.Reg.x1, Arm64.Reg.x24, Arm64.Reg.x25, first, second]

set_option maxRecDepth 8192 in
private theorem ctr_xor_enter_public {s t : Arm64.State}
    (same : PublicRegisters [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 30#5] s t)
    (entryS : CtrXorEntryAccess s) (entryT : CtrXorEntryAccess t) :
    decodedEvents ctrXorEnterCode s = decodedEvents ctrXorEnterCode t ∧ CtrBatchPublic (ctrXorEntry s) (ctrXorEntry t) := by
  let frameS := reserveLocals (Crypto.HMACSHA256.ARM64.enteredState s 96#64) ctrXorLocals
  let frameT := reserveLocals (Crypto.HMACSHA256.ARM64.enteredState t 96#64) ctrXorLocals
  let argsS := runDecoded xorArguments frameS
  let argsT := runDecoded xorArguments frameT
  have beginS := enter_caller s ctrXorLocals entryS.aligned entryS.frameAligned entryS.savedWrite
  have beginT := enter_caller t ctrXorLocals entryT.aligned entryT.frameAligned entryT.savedWrite
  have framePC : frameS.pc = frameT.pc := congrArg (fun p => p + 28#64 + 4#64) same.pc
  have frameSP : frameS.sp = frameT.sp := congrArg (fun p => p - 96#64 - 64#64) same.stack
  have prefixS := ctr_frame_enter_events s ctrXorLocals entryS.aligned entryS.frameAligned entryS.savedWrite
  have prefixT := ctr_frame_enter_events t ctrXorLocals entryT.aligned entryT.frameAligned entryT.savedWrite
  have head : decodedEvents (callerEnter ctrXorLocals) s = decodedEvents (callerEnter ctrXorLocals) t := by
    rw [prefixS, prefixT, same.pc, same.stack]
  have setup (u : Arm64.State) : decodedEvents xorArguments u = stepEvents u.pc u.sp [[], [], [], [], []] := rfl
  have middle : decodedEvents xorArguments frameS = decodedEvents xorArguments frameT := by rw [setup, setup, framePC, frameSP]
  obtain ⟨_, _, _, _, _, ptrS, memS, spS, _, pcS⟩ := xor_arguments_effect frameS
  obtain ⟨_, _, _, _, _, ptrT, memT, spT, _, pcT⟩ := xor_arguments_effect frameT
  have read (u : Arm64.State) (a : CtrXorEntryAccess u) :
      let frame := reserveLocals (Crypto.HMACSHA256.ARM64.enteredState u 96#64) ctrXorLocals
      let args := runDecoded xorArguments frame
      ∀ j : Fin 2, args.mem.canRead (args.readReg64 .x1 + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
    dsimp only
    intro j
    obtain ⟨_, _, _, _, _, pointer, memory, _, _, _⟩ := xor_arguments_effect
      (reserveLocals (Crypto.HMACSHA256.ARM64.enteredState u 96#64) ctrXorLocals)
    rw [pointer, memory]
    exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ (a.counterRead j)
  have left := load_counter_events argsS (by simpa using read s entryS 0) (read s entryS 1)
  have right := load_counter_events argsT (by simpa using read t entryT 0) (read t entryT 1)
  have pointer : argsS.readReg64 .x1 = argsT.readReg64 .x1 := ptrS.trans ((same.values 1#5 (by decide)).trans ptrT.symm)
  have stack : argsS.sp = argsT.sp := spS.trans (frameSP.trans spT.symm)
  have cursor : argsS.pc = argsT.pc := pcS.trans ((congrArg (· + 20#64) framePC).trans pcT.symm)
  have tail : decodedEvents loadCounterCode argsS = decodedEvents loadCounterCode argsT := by rw [left, right, pointer, stack, cursor]
  obtain ⟨_, keyS, sourceS, targetS, sizeS, modeS, _, stackS, _, cursorS⟩ := ctr_xor_entry_effect s entryS
  obtain ⟨_, keyT, sourceT, targetT, sizeT, modeT, _, stackT, _, cursorT⟩ := ctr_xor_entry_effect t entryT
  refine ⟨?_, ⟨cursorS.trans ((congrArg (· + 64#64) same.pc).trans cursorT.symm), stackS.trans (frameSP.trans stackT.symm),
    keyS.trans ((same.values 0#5 (by decide)).trans keyT.symm),
    sourceS.trans ((same.values 2#5 (by decide)).trans sourceT.symm), targetS.trans ((same.values 3#5 (by decide)).trans targetT.symm),
    sizeS.trans ((same.values 4#5 (by decide)).trans sizeT.symm), modeS.trans ((same.values 5#5 (by decide)).trans modeT.symm)⟩⟩
  simp only [ctrXorEnterCode, decodedEvents_append, run_append, beginS, beginT]
  exact congrArg₂ List.append (congrArg₂ List.append head middle) tail

private theorem ctr_exhausted_events (s : Arm64.State) (zero : s.readReg64 .x22 = 0#64) :
    decodedEvents [ctrExhausted] s = [⟨s.pc, s.pc + 0x98#64, s.sp, s.sp, []⟩] := by
  simp [ctrExhausted, decodedEvents, instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.State.readReg, zero]

set_option maxRecDepth 8192 in
private theorem ctr_xor_leave_trace {base : BitVec 64} (s : Arm64.State) (access : CtrXorCallAccess s)
    {events : List InstructionObservation} (ran : CtrNativeRun base s events (ctrXorExit s)) :
    decodedEvents (callerLeave ctrXorLocals) (ctrXorExit s) =
      ctrFrameLeaveEvents (ctrXorExit s).pc (savedFrame s - 64#64) (s.readReg64 .lr) ctrXorLocals := by
  let exit := ctrXorExit s
  have outSP : exit.sp = savedFrame s - 64#64 :=
    (ctr_loop_exhausted (ctrXorEntry s) access.iteration).2.2.1.trans (ctr_xor_entry_effect s access.entry).2.2.2.2.2.2.2.1
  have restoredSP : exit.sp + ctrXorLocals.zeroExtend 64 = savedFrame s := by
    rw [outSP]
    exact BitVec.sub_add_cancel _ _
  have aligned : (releaseLocals exit ctrXorLocals).spAligned = true := by
    change ((exit.sp + ctrXorLocals.zeroExtend 64) &&& 15#64 == 0#64) = true
    rw [restoredSP, access.entry.frameAligned]
    rfl
  have reads (i : Fin 12) : exit.mem.canRead (exit.sp + ctrXorLocals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [restoredSP]
    exact ran.keeps_read _ _ (access.savedRead i)
  have link := (ctr_xor_call_registers s access).1
  change (runDecoded (callerLeave ctrXorLocals) exit).pc = _ at link
  rw [leave_caller exit ctrXorLocals aligned reads] at link
  change exit.mem.read64 (exit.sp + ctrXorLocals.zeroExtend 64 + 8#64) = s.readReg64 .lr at link
  rw [ctr_frame_leave_events exit ctrXorLocals (s.readReg64 .lr) aligned reads link, outSP]

set_option maxRecDepth 8192 in
theorem ctr_xor_public_trace {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 30#5] s t)
    (pc : s.pc = CtrRoutine.xor.address base) (accessS : CtrXorCallAccess s) (accessT : CtrXorCallAccess t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : ctrXorEvents s = ctrXorEvents t := by
  let left := ctrXorEntry s
  let right := ctrXorEntry t
  obtain ⟨head, ready⟩ := ctr_xor_enter_public same accessS.entry accessT.entry
  obtain ⟨_, _, _, _, _, _, _, _, statusS, cursorS⟩ := ctr_xor_entry_effect s accessS.entry
  obtain ⟨_, _, _, _, _, _, _, _, statusT, _⟩ := ctr_xor_entry_effect t accessT.entry
  have origin := pc.trans (BitVec.add_zero _).symm
  have startS : (runDecoded ctrXorEnterCode s).status = .Running := by rw [ctr_xor_entry_decoded, statusS]; exact liveS
  have startT : (runDecoded ctrXorEnterCode t).status = .Running := by rw [ctr_xor_entry_decoded, statusT]; exact liveT
  have frontS := native_observed_fragment (routine := .xor) ctr_xor_replay_bound.1 origin codeS startS
  have frontT := native_observed_fragment (routine := .xor) ctr_xor_replay_bound.1 (same.pc.symm.trans origin) codeT startT
  rw [ctr_xor_entry_decoded] at frontS frontT
  have atBatch : left.pc = CtrRoutine.xor.address base + 0x40#64 := cursorS.trans (congrArg (· + 0x40#64) pc)
  have counts : ctrBatches left = ctrBatches right := by
    unfold ctrBatches remaining
    rw [show left.readReg64 .x22 = right.readReg64 .x22 from ready.remaining]
  have aT := accessT.iteration
  rw [← counts] at aT
  obtain ⟨batches, stable⟩ := ctr_batches_public_trace (ctrBatches left) ready atBatch accessS.iteration aT
    frontS.done_running frontT.done_running (frontS.keeps_code codeS) (frontT.keeps_code codeT)
  rw [counts] at batches stable
  have batchTrace : ctrBatchesEvents left (ctrBatches left) = ctrBatchesEvents right (ctrBatches right) := by
    rw [counts]; exact batches
  have lastState : CtrBatchPublic (entryBatches s) (entryBatches t) := by
    change CtrBatchPublic (runCtrBatches left (ctrBatches left)) (runCtrBatches right (ctrBatches right))
    rw [counts]; exact stable
  have loopS := ctr_batches_observed base left (ctrBatches left) accessS.iteration atBatch frontS.done_running (frontS.keeps_code codeS)
  have loopT := ctr_batches_observed base right (ctrBatches right) accessT.iteration (ready.pc.symm.trans atBatch) frontT.done_running
    (frontT.keeps_code codeT)
  have pathS := frontS.append loopS
  have pathT := frontT.append loopT
  obtain ⟨_, leavePCS, _, leaveStatusS⟩ := ctr_loop_exhausted left accessS.iteration
  obtain ⟨_, leavePCT, _, leaveStatusT⟩ := ctr_loop_exhausted right accessT.iteration
  have stopS : (entryBatches s).readReg64 .x22 = 0#64 := by
    have covers : remaining left ≤ 64 * ctrBatches left := by unfold ctrBatches; omega
    apply BitVec.eq_of_toNat_eq
    change remaining (entryBatches s) = 0
    exact (ctr_batches_effect left (ctrBatches left) accessS.iteration).1.trans (Nat.sub_eq_zero_of_le covers)
  have stopT := lastState.remaining.symm.trans stopS
  have branchTrace : decodedEvents [ctrExhausted] (entryBatches s) = decodedEvents [ctrExhausted] (entryBatches t) := by
    rw [ctr_exhausted_events _ stopS, ctr_exhausted_events _ stopT, lastState.pc, lastState.stack]
  have atGuardS : (entryBatches s).pc = CtrRoutine.xor.address base + 0x40#64 :=
    (ctr_batches_effect left (ctrBatches left) accessS.iteration).2.2.2.2.2.2.2.2.trans atBatch
  have exitS := native_observed_fragment (routine := .xor) ctr_batch_replay_bound.1 atGuardS (pathS.keeps_code codeS)
    (leaveStatusS.trans frontS.done_running)
  have exitT := native_observed_fragment (routine := .xor) ctr_batch_replay_bound.1 (lastState.pc.symm.trans atGuardS)
    (pathT.keeps_code codeT) (leaveStatusT.trans frontT.done_running)
  have tailS := ctr_xor_leave_trace s accessS (pathS.append exitS)
  have tailT := ctr_xor_leave_trace t accessT (pathT.append exitT)
  have leavePC : (ctrXorExit s).pc = (ctrXorExit t).pc := leavePCS.trans ((congrArg (· + 0x98#64) ready.pc).trans leavePCT.symm)
  have top : savedFrame s - 64#64 = savedFrame t - 64#64 := congrArg (fun p => p - 96#64 - 64#64) same.stack
  have tail : decodedEvents (callerLeave ctrXorLocals) (ctrXorExit s) = decodedEvents (callerLeave ctrXorLocals) (ctrXorExit t) := by
    rw [tailS, tailT, leavePC, top, show s.readReg64 .lr = t.readReg64 .lr from same.values 30#5 (by decide)]
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append head batchTrace) branchTrace) tail

end Crypto.AES128CTR.ARM64
