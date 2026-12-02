import Proofs.AES128CTR.ARM64ExpandCall
import Proofs.AES128CTR.ARM64RawReplay
import Proofs.AES128CTR.ARM64ScheduleReplay
import Proofs.AES128CTR.ARM64TraceFrames

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded read8_of_cell)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256.ARM64 (enteredState writeWords_outside decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine callerEnter callerLeave enter_caller reserveLocals releaseLocals leave_caller)
open Crypto.Reference (AES128Key)

set_option maxRecDepth 8192 in
theorem expand_replay_bound :
    checkStraightLine (routineImage expandInstructions) 0 (callerEnter expandCallLocals) = true ∧
    checkStraightLine (routineImage expandInstructions) 0x20 expandEntryCode = true ∧
    checkStraightLine (routineImage expandInstructions) 0xa8 [resetScheduleIndex] = true ∧
    checkStraightLine (routineImage expandInstructions) 0xdc (callerLeave expandCallLocals) = true := by
  decide +kernel

private theorem expand_entry_pc (s : Arm64.State) (access : ExpandCallAccess s) :
    (expandCallEntry s).pc = s.pc + 32#64 := by
  unfold expandCallEntry
  rw [enter_caller s expandCallLocals access.aligned access.frameAligned access.frameWrite]
  change s.pc + 28#64 + 4#64 = _
  simp [BitVec.add_assoc]

attribute [local irreducible] runDecoded runRawExpansion runScheduleRounds

def expandBodyEvents (s : Arm64.State) : List InstructionObservation :=
  let start := expandInitialState s
  ((decodedEvents expandEntryCode s ++ rawExpansionEvents start 40) ++ decodedEvents [resetScheduleIndex] (runRawExpansion start 40)) ++
    scheduleEvents (expandScheduleEntry s) 11

def expandEvents (s : Arm64.State) : List InstructionObservation :=
  (decodedEvents (callerEnter expandCallLocals) s ++ expandBodyEvents (expandCallEntry s)) ++
    decodedEvents (callerLeave expandCallLocals) (expandCallBody s)

def expandBudget : Nat := 8 + (6 + 40 * rawWordBudget + 1 + 11 * 170) + 8

theorem expand_event_bound (s : Arm64.State) : (expandEvents s).length ≤ expandBudget := by
  simp only [expandEvents, expandBodyEvents, List.length_append, List.length_singleton, decodedEvents_length, schedule_event_count]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (raw_expansion_event_bound (expandInitialState (expandCallEntry s)) 40) 6) 1) (11 * 170)) 8) 8

theorem expansion_initial_words (s : Arm64.State) (key : AES128Key)
    (aligned : s.spAligned = true) (low : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (high : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (stackLow : s.mem.canWrite s.sp 8 = true) (stackHigh : s.mem.canWrite (s.sp + 8#64) 8 = true)
    (bytes : ∀ i : Fin 16, s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) = key[i].toBitVec) :
    ∀ i : Fin 44, i.val < 4 → (expandInitialState s).mem.read32 (rawWordAddress (expandInitialState s) i.val) =
      (initialWords key).getD i.val 0 := by
  obtain ⟨mem, _, _, _, _, stack, _, _⟩ := expand_key_entry_effect s aligned low high stackLow stackHigh
  intro i first
  change (runDecoded expandEntryCode s).mem.read32 (rawWordAddress (runDecoded expandEntryCode s) i.val) = _
  rw [mem, rawWordAddress, stack]
  exact initial_key_word s key bytes ⟨i.val, first⟩

private structure ExpandBodyReplay (base : BitVec 64) (s : Arm64.State) : Prop where
  entry : CtrNativeRun base s (decodedEvents expandEntryCode s) (expandInitialState s)
  raw : CtrNativeRun base (expandInitialState s) (rawExpansionEvents (expandInitialState s) 40) (runRawExpansion (expandInitialState s) 40)
  reset : CtrNativeRun base (runRawExpansion (expandInitialState s) 40)
    (decodedEvents [resetScheduleIndex] (runRawExpansion (expandInitialState s) 40)) (expandScheduleEntry s)
  schedule : CtrNativeRun base (expandScheduleEntry s) (scheduleEvents (expandScheduleEntry s) 11) (runKeyExpansion s)
  rawPC : (expandInitialState s).pc = CtrRoutine.expand.address base + 0x38#64
  schedulePC : (expandScheduleEntry s).pc = CtrRoutine.expand.address base + 0xac#64
  scheduleZero : (expandScheduleEntry s).readReg64 .x21 = 0#64

private theorem key_expansion_body_path (base : BitVec 64) (s : Arm64.State) (key : AES128Key)
    (access : ExpandKeyAccess s)
    (bytes : ∀ i : Fin 16, s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) = key[i].toBitVec)
    (pc : s.pc = CtrRoutine.expand.address base + 0x20#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    ExpandBodyReplay base s := by
  let start := expandInitialState s
  let raw := runRawExpansion start 40
  let rounds := expandScheduleEntry s
  obtain ⟨mem, _, _, index, _, stack, status, cursor⟩ :=
    expand_key_entry_effect s access.aligned access.sourceLow access.sourceHigh access.stackLow access.stackHigh
  have active : start.status = .Running := status.trans live
  have head := native_observed_fragment (routine := .expand) expand_replay_bound.2.1 pc loaded active
  have atRaw : start.pc = CtrRoutine.expand.address base + 0x38#64 := by
    change (runDecoded expandEntryCode s).pc = _
    rw [cursor, pc, BitVec.add_assoc]
    rfl
  have initial := expansion_initial_words s key access.aligned access.sourceLow access.sourceHigh access.stackLow access.stackHigh bytes
  have words := raw_expansion_observed base start key 40 (by decide) index initial access.raw atRaw
    active (head.keeps_code loaded)
  have before := head.append words
  obtain ⟨_, _, _, _, _, rawStatus, rawPC⟩ := raw_expansion_effect start key 40 (by decide) index initial access.raw
  have atReset : raw.pc = CtrRoutine.expand.address base + 0xa8#64 := by
    rw [rawPC, if_pos rfl, atRaw, BitVec.add_assoc]
    rfl
  obtain ⟨resetCount, _, _, _, beginStatus, beginPC⟩ := begin_schedule_effect raw
  have ready : rounds.status = .Running := beginStatus.trans (rawStatus.trans active)
  have reset := native_observed_fragment (routine := .expand) expand_replay_bound.2.2.1 atReset
    (before.keeps_code loaded) ready
  have prepared := before.append reset
  have atSchedule : rounds.pc = CtrRoutine.expand.address base + 0xac#64 := by
    change (beginSchedule raw).pc = _
    rw [beginPC, atReset, BitVec.add_assoc]
    rfl
  have schedule := schedule_loop_observed base rounds 11 (by decide) resetCount access.rounds access.separate
    atSchedule ready (prepared.keeps_code loaded)
  exact ⟨head, words, reset, schedule, atRaw, atSchedule, resetCount⟩

theorem key_expansion_body_observed (base : BitVec 64) (s : Arm64.State) (key : AES128Key) (access : ExpandKeyAccess s)
    (bytes : ∀ i : Fin 16, s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) = key[i].toBitVec)
    (pc : s.pc = CtrRoutine.expand.address base + 0x20#64) (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (expandBodyEvents s) (runKeyExpansion s) := by
  have path := key_expansion_body_path base s key access bytes pc live loaded
  exact ((path.entry.append path.raw).append path.reset).append path.schedule

private theorem expansion_call_bytes (s : Arm64.State) (key : AES128Key) (access : ExpandCallAccess s)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec) :
    ∀ i : Fin 16, (expandCallEntry s).mem.read8 ((expandCallEntry s).readReg64 .x0 + BitVec.ofNat 64 i.val) = key[i].toBitVec := by
  obtain ⟨memory, _, source, _, _⟩ := expand_call_entry_effect s access
  intro i
  change (expandCallEntry s).mem.read8 (atByte ((expandCallEntry s).readReg64 .x0) i.val) = _
  rw [memory, source, ← encoded i]
  exact read8_of_cell _ (writeWords_outside _ _ _ _ _ (access.keyOutsideSave i))

theorem expand_call_native_observed (base : BitVec 64) (s : Arm64.State) (key : AES128Key)
    (access : ExpandCallAccess s)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (pc : s.pc = CtrRoutine.expand.address base) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (expandEvents s) (executeExpandCall s) := by
  let ready := expandCallEntry s
  let out := expandCallBody s
  obtain ⟨memory, _, source, _, status⟩ := expand_call_entry_effect s access
  have start : s.pc = CtrRoutine.expand.address base + BitVec.ofNat 64 0 := pc.trans (BitVec.add_zero _).symm
  have active : ready.status = .Running := status.trans live
  have entry := native_observed_fragment (routine := .expand) expand_replay_bound.1 start loaded active
  have bodyPC : ready.pc = CtrRoutine.expand.address base + 0x20#64 := (expand_entry_pc s access).trans (congrArg (· + 0x20#64) pc)
  have bytes := expansion_call_bytes s key access encoded
  have body := key_expansion_body_observed base ready key access.body bytes bodyPC active (entry.keeps_code loaded)
  have path := entry.append body
  have retPC : out.pc = CtrRoutine.expand.address base + 0xdc#64 := by
    change (runKeyExpansion ready).pc = _
    rw [(key_expansion_body_ref ready key access.body bytes).2.2.2.2, bodyPC, BitVec.add_assoc]
    rfl
  have done : (runDecoded (callerLeave expandCallLocals) out).status = .Running :=
    (expand_call_ref s key access encoded).2.2.2.1.trans live
  have restore := native_observed_fragment (routine := .expand) expand_replay_bound.2.2.2 retPC (path.keeps_code loaded) done
  exact path.append restore

theorem expand_call_native_replay (base : BitVec 64) (s : Arm64.State) (key : AES128Key) (access : ExpandCallAccess s)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (pc : s.pc = CtrRoutine.expand.address base) (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (executeExpandCall s) :=
  ⟨expandEvents s, expand_call_native_observed base s key access encoded pc live loaded⟩

set_option maxRecDepth 8192 in
private theorem key_expansion_body_public {base : BitVec 64} {s t : Arm64.State} (keyS keyT : AES128Key)
    (same : PublicRegisters [0#5, 1#5] s t) (pc : s.pc = CtrRoutine.expand.address base + 0x20#64)
    (accessS : ExpandKeyAccess s) (accessT : ExpandKeyAccess t)
    (bytesS : ∀ i : Fin 16, s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) = keyS[i].toBitVec)
    (bytesT : ∀ i : Fin 16, t.mem.read8 (t.readReg64 .x0 + BitVec.ofNat 64 i.val) = keyT[i].toBitVec)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : expandBodyEvents s = expandBodyEvents t := by
  let startS := expandInitialState s
  let startT := expandInitialState t
  let rawS := runRawExpansion startS 40
  let rawT := runRawExpansion startT 40
  have pS := key_expansion_body_path base s keyS accessS bytesS pc liveS codeS
  have pT := key_expansion_body_path base t keyT accessT bytesT (same.pc.symm.trans pc) liveT codeT
  have openS := replay_observed_fragment (routine := .expand) expand_replay_bound.2.1 pc codeS pS.entry.done_running
  have openT := replay_observed_fragment (routine := .expand) expand_replay_bound.2.1 (same.pc.symm.trans pc) codeT pT.entry.done_running
  have shape : expandEntryCode = .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0 :: expandEntryCode.drop 1 := rfl
  rw [shape] at openS openT
  have head := (replay_public_after_transfer (outputs := [0#5, 1#5, 19#5]) openS openT same
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
  obtain ⟨_, _, outS, countS, ptrS, spS, _, _⟩ :=
    expand_key_entry_effect s accessS.aligned accessS.sourceLow accessS.sourceHigh accessS.stackLow accessS.stackHigh
  obtain ⟨_, _, outT, countT, ptrT, spT, _, _⟩ :=
    expand_key_entry_effect t accessT.aligned accessT.sourceLow accessT.sourceHigh accessT.stackLow accessT.stackHigh
  have rawPublic : PublicRegisters [21#5, 22#5] startS startT := by
    refine ⟨pS.rawPC.trans pT.rawPC.symm, spS.trans (same.stack.trans spT.symm), ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact countS.trans countT.symm
    · exact ptrS.trans ((congrArg (· + 0xe60#64) same.pc).trans ptrT.symm)
  have initialS := expansion_initial_words s keyS accessS.aligned accessS.sourceLow accessS.sourceHigh accessS.stackLow accessS.stackHigh bytesS
  have initialT := expansion_initial_words t keyT accessT.aligned accessT.sourceLow accessT.sourceHigh accessT.stackLow accessT.stackHigh bytesT
  have entryCodeS := pS.entry.keeps_code codeS
  have entryCodeT := pT.entry.keeps_code codeT
  have raw := raw_expansion_public_trace keyS keyT 40 (by decide) rawPublic pS.rawPC countS countT initialS initialT accessS.raw accessT.raw
    pS.entry.done_running pT.entry.done_running entryCodeS entryCodeT
  obtain ⟨_, _, outputS, _, rawSpS, _, rawPcS⟩ := raw_expansion_effect startS keyS 40 (by decide) countS initialS accessS.raw
  obtain ⟨_, _, outputT, _, rawSpT, _, rawPcT⟩ := raw_expansion_effect startT keyT 40 (by decide) countT initialT accessT.raw
  have equalSp : rawS.sp = rawT.sp := rawSpS.trans (rawPublic.stack.trans rawSpT.symm)
  have equalPc : rawS.pc = rawT.pc := by rw [rawPcS, rawPcT, rawPublic.pc]
  have reset : decodedEvents [resetScheduleIndex] rawS = decodedEvents [resetScheduleIndex] rawT := by
    change ([⟨rawS.pc, rawS.pc + 4#64, rawS.sp, rawS.sp, []⟩] : List InstructionObservation) =
      [⟨rawT.pc, rawT.pc + 4#64, rawT.sp, rawT.sp, []⟩]
    rw [equalPc, equalSp]
  obtain ⟨_, toS, _, stackS, _, _⟩ := begin_schedule_effect rawS
  obtain ⟨_, toT, _, stackT, _, _⟩ := begin_schedule_effect rawT
  have schedulePublic : PublicRegisters [20#5, 21#5] (expandScheduleEntry s) (expandScheduleEntry t) := by
    refine ⟨pS.schedulePC.trans pT.schedulePC.symm, stackS.trans (equalSp.trans stackT.symm), ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact (toS.trans (outputS.trans outS)).trans ((same.values 1#5 (by decide)).trans (toT.trans (outputT.trans outT)).symm)
    · exact pS.scheduleZero.trans pT.scheduleZero.symm
  have schedule := schedule_public_trace 11 (by decide) schedulePublic pS.schedulePC pS.scheduleZero pT.scheduleZero
    accessS.rounds accessT.rounds accessS.separate accessT.separate pS.reset.done_running pT.reset.done_running
    (pS.reset.keeps_code (pS.raw.keeps_code entryCodeS)) (pT.reset.keeps_code (pT.raw.keeps_code entryCodeT))
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append head raw) reset) schedule

set_option maxRecDepth 8192 in
private theorem expand_call_leave_trace {base : BitVec 64} (s : Arm64.State) (key : AES128Key) (access : ExpandCallAccess s)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    {events : List InstructionObservation} (ran : CtrNativeRun base s events (expandCallBody s)) :
    decodedEvents (callerLeave expandCallLocals) (expandCallBody s) = ctrFrameLeaveEvents (expandCallBody s).pc
      (savedFrame s - expandCallLocals.zeroExtend 64) (s.readReg64 .lr) expandCallLocals := by
  let out := expandCallBody s
  have orig := expand_call_entry_effect s access
  have effect := key_expansion_body_ref (expandCallEntry s) key access.body (expansion_call_bytes s key access encoded)
  have outSP : out.sp = savedFrame s - expandCallLocals.zeroExtend 64 := effect.2.2.1.trans orig.2.1
  have restoredSP : out.sp + expandCallLocals.zeroExtend 64 = savedFrame s := by rw [outSP, BitVec.sub_add_cancel]
  have aligned : (releaseLocals out expandCallLocals).spAligned = true := by
    change ((out.sp + expandCallLocals.zeroExtend 64) &&& 15#64 == 0#64) = true
    rw [restoredSP, access.frameAligned]
    rfl
  have readable (i : Fin 12) : out.mem.canRead (out.sp + expandCallLocals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [restoredSP]
    exact ran.keeps_read _ _ (access.frameRead i)
  have link := (expand_call_ref s key access encoded).2.1
  change (runDecoded (callerLeave expandCallLocals) out).pc = _ at link
  rw [leave_caller out expandCallLocals aligned readable] at link
  change out.mem.read64 (out.sp + expandCallLocals.zeroExtend 64 + 8#64) = s.readReg64 .lr at link
  rw [ctr_frame_leave_events out expandCallLocals (s.readReg64 .lr) aligned readable link, outSP]

set_option maxRecDepth 8192 in
theorem expand_call_public_trace {base : BitVec 64} {s t : Arm64.State} (keyS keyT : AES128Key)
    (same : PublicRegisters [0#5, 1#5, 30#5] s t) (pc : s.pc = CtrRoutine.expand.address base)
    (accessS : ExpandCallAccess s) (accessT : ExpandCallAccess t)
    (encodedS : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = keyS[i].toBitVec)
    (encodedT : ∀ i : Fin 16, t.mem.read8 (atByte (t.readReg64 .x0) i.val) = keyT[i].toBitVec)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : expandEvents s = expandEvents t := by
  let startS := expandCallEntry s
  let startT := expandCallEntry t
  have preS := ctr_frame_enter_events s expandCallLocals accessS.aligned accessS.frameAligned accessS.frameWrite
  have preT := ctr_frame_enter_events t expandCallLocals accessT.aligned accessT.frameAligned accessT.frameWrite
  have head : decodedEvents (callerEnter expandCallLocals) s = decodedEvents (callerEnter expandCallLocals) t := by
    rw [preS, preT, same.pc, same.stack]
  obtain ⟨_, spS, keyPtrS, slotS, statusS⟩ := expand_call_entry_effect s accessS
  obtain ⟨_, spT, keyPtrT, slotT, statusT⟩ := expand_call_entry_effect t accessT
  have atS := expand_entry_pc s accessS
  have atT := expand_entry_pc t accessT
  have stack : savedFrame s - expandCallLocals.zeroExtend 64 = savedFrame t - expandCallLocals.zeroExtend 64 :=
    congrArg (fun v => v - 96#64 - expandCallLocals.zeroExtend 64) same.stack
  have ready : PublicRegisters [0#5, 1#5] startS startT := by
    refine ⟨atS.trans ((congrArg (· + 32#64) same.pc).trans atT.symm), spS.trans (stack.trans spT.symm), ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact keyPtrS.trans ((same.values 0#5 (by decide)).trans keyPtrT.symm)
    · exact slotS.trans ((same.values 1#5 (by decide)).trans slotT.symm)
  have origin := pc.trans (BitVec.add_zero _).symm
  have atBody := atS.trans (congrArg (· + 32#64) pc)
  have frontS := native_observed_fragment (routine := .expand) expand_replay_bound.1 origin codeS (statusS.trans liveS)
  have frontT := native_observed_fragment (routine := .expand) expand_replay_bound.1 (same.pc.symm.trans origin) codeT (statusT.trans liveT)
  have bytesS := expansion_call_bytes s keyS accessS encodedS
  have bytesT := expansion_call_bytes t keyT accessT encodedT
  have bodyCodeS := frontS.keeps_code codeS
  have bodyCodeT := frontT.keeps_code codeT
  have body := key_expansion_body_public keyS keyT ready atBody accessS.body accessT.body bytesS bytesT
    frontS.done_running frontT.done_running bodyCodeS bodyCodeT
  have ranS := key_expansion_body_observed base startS keyS accessS.body bytesS atBody frontS.done_running bodyCodeS
  have ranT := key_expansion_body_observed base startT keyT accessT.body bytesT (ready.pc.symm.trans atBody) frontT.done_running bodyCodeT
  have tailS := expand_call_leave_trace s keyS accessS encodedS (frontS.append ranS)
  have tailT := expand_call_leave_trace t keyT accessT encodedT (frontT.append ranT)
  have bodyS := (key_expansion_body_ref startS keyS accessS.body bytesS).2.2.2.2
  have bodyT := (key_expansion_body_ref startT keyT accessT.body bytesT).2.2.2.2
  have outPC : (expandCallBody s).pc = (expandCallBody t).pc := bodyS.trans ((congrArg (· + 188#64) ready.pc).trans bodyT.symm)
  have tail : decodedEvents (callerLeave expandCallLocals) (expandCallBody s) = decodedEvents (callerLeave expandCallLocals) (expandCallBody t) := by
    rw [tailS, tailT, outPC, stack, show s.readReg64 .lr = t.readReg64 .lr from same.values 30#5 (by decide)]
  exact congrArg₂ List.append (congrArg₂ List.append head body) tail

end Crypto.AES128CTR.ARM64
