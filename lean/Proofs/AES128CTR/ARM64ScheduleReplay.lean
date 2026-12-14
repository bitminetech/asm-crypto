import Proofs.AES128CTR.ARM64ScheduleLoop
import Proofs.AES128CTR.ARM64BitsliceTrace
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.Poly1305.ARM64AeadTraceFragments

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append decodedEvents_length)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine run_append stepEvents)

def scheduleSetup : List Arm64.Instr := [.adr false .x1 0xdc8#64]

set_option maxRecDepth 8192 in
theorem schedule_replay_bound :
    checkStraightLine (routineImage expandInstructions) 0xac (loadRoundWords ++ copyRoundWords) = true ∧
    checkStraightLine (routineImage expandInstructions) 0xc8 scheduleSetup = true ∧
    CtrRoutine.expand.decode 0xcc = some (.bl 0x1e4#64) ∧
    BitVec.ofNat 64 CtrRoutine.expand.offset + (0xcc#64 + 0x1e4#64) = BitVec.ofNat 64 CtrRoutine.bitslice.offset ∧
    checkStraightLine (routineImage expandInstructions) 0xd0 scheduleControl = true := by
  decide +kernel

private theorem schedule_staging_decoded (s : Arm64.State) :
    runDecoded (loadRoundWords ++ copyRoundWords) s = expandRoundStaged s := by
  simp only [run_append, expandRoundStaged]

private theorem schedule_setup_values (s : Arm64.State) : let out := runDecoded scheduleSetup s
    out.pc = s.pc + 4#64 ∧ out.status = s.status := ⟨rfl, rfl⟩

attribute [local irreducible] runDecoded expandRoundStaged expandRoundEntry expandRound

private def scheduleCopyEvents (s : Arm64.State) := decodedEvents (loadRoundWords ++ copyRoundWords) s
private def scheduleCallEvents (s : Arm64.State) := preparedCallEvents scheduleSetup 0x1e4#64 (expandRoundStaged s)
private def scheduleRoundEvents (s : Arm64.State) : List InstructionObservation :=
  ((scheduleCopyEvents s ++ scheduleCallEvents s) ++ bitsliceEvents (expandRoundEntry s)) ++ decodedEvents scheduleControl (expandRound s)

def scheduleEvents (s : Arm64.State) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => scheduleEvents s n ++ scheduleRoundEvents (runScheduleRounds s n)

theorem schedule_event_count (s : Arm64.State) (n : Nat) : (scheduleEvents s n).length = n * 172 := by
  have round (u : Arm64.State) : (scheduleRoundEvents u).length = 172 := by
    simp only [scheduleRoundEvents, scheduleCopyEvents, scheduleCallEvents, preparedCallEvents, List.length_append,
      decodedEvents_length, List.length_singleton, bitslice_event_count]
    rfl
  induction n with
  | zero => rfl
  | succ n ih => simp only [scheduleEvents, List.length_append, ih, round, Nat.succ_mul]

private theorem stage_schedule_replay (base : BitVec 64) (s : Arm64.State)
    (low : s.mem.canRead (roundBlockAddress s) 8 = true)
    (high : s.mem.canRead (roundBlockAddress s + 8#64) 8 = true)
    (output : ∀ i : Fin 8, s.mem.canWrite (roundOutputAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (pc : s.pc = CtrRoutine.expand.address base + 0xac#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    let out := expandRoundStaged s
    CtrNativeRun base s (scheduleCopyEvents s) out ∧
      out.pc = CtrRoutine.expand.address base + 0xc8#64 ∧ out.status = .Running ∧
      out.readReg64 .x0 = roundOutputAddress s := by
  let words := runDecoded loadRoundWords s
  obtain ⟨_, _, address, mem, _, status, cursor, _⟩ := load_round_effect s low high
  have writable (i : Fin 8) : words.mem.canWrite (words.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [mem, address]
    exact output i
  obtain ⟨_, regs, _, copied, endPC⟩ := copy_round_effect words writable
  have running : (runDecoded (loadRoundWords ++ copyRoundWords) s).status = .Running := by
    rw [run_append]
    exact copied.trans (status.trans live)
  have trace := native_observed_fragment (routine := .expand) schedule_replay_bound.1 pc loaded running
  rw [schedule_staging_decoded] at trace running
  refine ⟨trace, ?_, running, ?_⟩
  · rw [← schedule_staging_decoded, run_append, endPC, cursor, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [← schedule_staging_decoded, run_append]
    change (runDecoded copyRoundWords words).readReg64 .x0 = _
    have saved : (runDecoded copyRoundWords words).readReg64 .x0 = words.readReg64 .x0 := by
      unfold Arm64.State.readReg64
      rw [regs]
    exact saved.trans address

theorem schedule_call_observed (base : BitVec 64) (s : Arm64.State)
    (low : s.mem.canRead (roundBlockAddress s) 8 = true)
    (high : s.mem.canRead (roundBlockAddress s + 8#64) 8 = true)
    (output : ∀ i : Fin 8, s.mem.canWrite (roundOutputAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (pc : s.pc = CtrRoutine.expand.address base + 0xac#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (scheduleCopyEvents s ++ scheduleCallEvents s) (expandRoundEntry s) ∧
      (expandRoundEntry s).pc = CtrRoutine.bitslice.address base ∧
      (∀ i : Fin 8, (expandRoundEntry s).mem.canWrite (bitsliceBuffer (expandRoundEntry s) + BitVec.ofNat 64 (8 * i.val)) 8 = true) ∧
      bitsliceBuffer (expandRoundEntry s) = roundOutputAddress s := by
  let ready := expandRoundStaged s
  let entry := expandRoundEntry s
  obtain ⟨copied, cursor, active, pointer⟩ := stage_schedule_replay base s low high output pc live loaded
  obtain ⟨preparePC, setupStatus⟩ := schedule_setup_values ready
  have atCall : (runDecoded scheduleSetup ready).pc = CtrRoutine.expand.address base + 0xcc#64 := by
    rw [preparePC, cursor, BitVec.add_assoc]
    rfl
  obtain ⟨call, arrival, _⟩ :=
    native_observed_call (caller := .expand) (callee := .bitslice) (d := 0x1e4#64)
      schedule_replay_bound.2.1 cursor atCall (copied.keeps_code loaded) (setupStatus.trans active)
      (by decide) schedule_replay_bound.2.2.1 schedule_replay_bound.2.2.2.1
  have shape : runDecoded (scheduleSetup ++ [.bl 0x1e4#64]) ready = entry := by
    unfold entry expandRoundEntry
    rfl
  rw [shape] at call arrival
  have path := copied.append call
  have buffer : bitsliceBuffer entry = roundOutputAddress s := by
    unfold entry expandRoundEntry
    exact (round_call_effect ready).1.trans pointer
  have granted (i : Fin 8) : entry.mem.canWrite (bitsliceBuffer entry + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [buffer]
    exact (path.keeps_write _ _).trans (output i)
  exact ⟨path, arrival, granted, buffer⟩

private theorem schedule_round_observed (base : BitVec 64) (s : Arm64.State) (i : Fin 11)
    (access : ExpandRoundAccess s) (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (pc : s.pc = CtrRoutine.expand.address base + 0xac#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (scheduleRoundEvents s) (writeScheduleRound s) := by
  obtain ⟨front, arrival, granted, _⟩ := schedule_call_observed base s access.low access.high access.output pc live loaded
  have transform := bitslice_native_observed base _ access.literal.toBitsliceReads granted arrival front.done_running (front.keeps_code loaded)
  have expanded : CtrNativeRun base s ((scheduleCopyEvents s ++ scheduleCallEvents s) ++ bitsliceEvents (expandRoundEntry s))
      (expandRound s) := by unfold expandRound; exact front.append transform
  obtain ⟨_, _, _, cursor, _⟩ := expand_round_effect s access
  have atControl : (expandRound s).pc = CtrRoutine.expand.address base + 0xd0#64 := by
    rw [cursor, pc, BitVec.add_assoc]
    rfl
  have done : (writeScheduleRound s).status = .Running := (write_schedule_round_effect s i index access).2.2.2.2.1.trans live
  unfold writeScheduleRound at done ⊢
  have control := native_observed_fragment (routine := .expand) schedule_replay_bound.2.2.2.2
    atControl (expanded.keeps_code loaded) done
  exact expanded.append control

theorem schedule_loop_observed (base : BitVec 64) (s : Arm64.State) (n : Nat) (limit : n ≤ 11)
    (zero : s.readReg64 .x21 = 0#64) (access : ∀ i < n, ExpandRoundAccess (runScheduleRounds s i))
    (apart : ScheduleDisjoint s) (pc : s.pc = CtrRoutine.expand.address base + 0xac#64)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (scheduleEvents s n) (runScheduleRounds s n) := by
  induction n with
  | zero => exact .nil _ live
  | succ n ih =>
    let i : Fin 11 := ⟨n, by omega⟩
    let prior := runScheduleRounds s n
    have earlier : ∀ j < n, ExpandRoundAccess (runScheduleRounds s j) := fun j h => access j (by omega)
    have prep := ih (by omega) earlier
    obtain ⟨_, _, _, count, _, status, cursor⟩ := schedule_rounds_effect s n (by omega) zero earlier apart
    have atLoop : prior.pc = CtrRoutine.expand.address base + 0xac#64 := by
      rw [cursor, if_neg (by omega : n ≠ 11)]
      exact pc
    have next := schedule_round_observed base prior i (access n (by omega)) count atLoop (status.trans live)
      (prep.keeps_code loaded)
    exact prep.append next

theorem schedule_loop_replay (base : BitVec 64) (s : Arm64.State) (n : Nat) (limit : n ≤ 11)
    (zero : s.readReg64 .x21 = 0#64) (access : ∀ i < n, ExpandRoundAccess (runScheduleRounds s i))
    (apart : ScheduleDisjoint s) (pc : s.pc = CtrRoutine.expand.address base + 0xac#64)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (runScheduleRounds s n) :=
  ⟨scheduleEvents s n, schedule_loop_observed base s n limit zero access apart pc live loaded⟩

set_option maxRecDepth 8192 in
private theorem schedule_stage_public {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters [20#5, 21#5] s t) (pc : s.pc = CtrRoutine.expand.address base + 0xac#64)
    (aS : ExpandRoundAccess s) (aT : ExpandRoundAccess t)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) :
    scheduleCopyEvents s = scheduleCopyEvents t ∧ PublicRegisters [0#5] (expandRoundStaged s) (expandRoundStaged t) := by
  obtain ⟨copyS, atS, statusS, targetS⟩ := stage_schedule_replay base s aS.low aS.high aS.output pc liveS codeS
  obtain ⟨copyT, atT, statusT, targetT⟩ := stage_schedule_replay base t aT.low aT.high aT.output (same.pc.symm.trans pc) liveT codeT
  let firstS := runDecoded loadRoundWords s
  let firstT := runDecoded loadRoundWords t
  obtain ⟨_, _, pointerS, _, spS, readS, pcS, _⟩ := load_round_effect s aS.low aS.high
  obtain ⟨_, _, pointerT, _, spT, readT, pcT, _⟩ := load_round_effect t aT.low aT.high
  have readBound : checkStraightLine (routineImage expandInstructions) 0xac loadRoundWords = true := by decide +kernel
  have loadS := replay_observed_fragment (routine := .expand) readBound pc codeS (readS.trans liveS)
  have loadT := replay_observed_fragment (routine := .expand) readBound (same.pc.symm.trans pc) codeT (readT.trans liveT)
  have shape : loadRoundWords = .addSubExt .W64 .ADD .x9 .sp .x21 .UXTX 4 :: loadRoundWords.drop 1 := rfl
  rw [shape] at loadS loadT
  have head := (replay_public_after_transfer (outputs := [9#5, 20#5, 21#5]) loadS loadT same
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
  have dest : roundOutputAddress s = roundOutputAddress t := by
    unfold roundOutputAddress
    rw [show s.readReg64 .x20 = t.readReg64 .x20 from same.values 20#5 (by decide),
      show s.readReg64 .x21 = t.readReg64 .x21 from same.values 21#5 (by decide)]
  have publicStage : PublicRegisters [0#5] firstS firstT := by
    refine ⟨pcS.trans ((congrArg (· + 12#64) same.pc).trans pcT.symm), spS.trans (same.stack.trans spT.symm), ?_⟩
    intro q member
    simp only [List.mem_singleton] at member
    subst q
    exact pointerS.trans (dest.trans pointerT.symm)
  have copyAt : firstS.pc = CtrRoutine.expand.address base + 0xb8#64 := by rw [pcS, pc, BitVec.add_assoc]; rfl
  have readNativeS := native_observed_fragment (routine := .expand) readBound pc codeS (readS.trans liveS)
  have readNativeT := native_observed_fragment (routine := .expand) readBound (same.pc.symm.trans pc) codeT (readT.trans liveT)
  have copyBound : checkStraightLine (routineImage expandInstructions) 0xb8 copyRoundWords = true := by decide +kernel
  have staged (u : Arm64.State) : runDecoded copyRoundWords (runDecoded loadRoundWords u) = expandRoundStaged u := by
    unfold expandRoundStaged
    rfl
  have doneS : (runDecoded copyRoundWords firstS).status = .Running := by rw [staged]; exact statusS
  have doneT : (runDecoded copyRoundWords firstT).status = .Running := by rw [staged]; exact statusT
  obtain ⟨tail, output⟩ := observed_fragment_public (routine := .expand) copyBound (by decide +kernel) (by decide +kernel)
    publicStage copyAt (readNativeS.keeps_code codeS) (readNativeT.keeps_code codeT) doneS doneT
  rw [staged, staged] at output
  refine ⟨?_, output⟩
  unfold scheduleCopyEvents
  rw [decodedEvents_append loadRoundWords, decodedEvents_append loadRoundWords]
  exact congrArg₂ List.append head tail

set_option maxRecDepth 8192 in
private theorem schedule_round_public {base : BitVec 64} {s t : Arm64.State} (i : Fin 11)
    (same : PublicRegisters [20#5, 21#5] s t) (pc : s.pc = CtrRoutine.expand.address base + 0xac#64)
    (aS : ExpandRoundAccess s) (aT : ExpandRoundAccess t)
    (indexS : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (indexT : t.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : scheduleRoundEvents s = scheduleRoundEvents t := by
  let startS := expandRoundStaged s
  let startT := expandRoundStaged t
  obtain ⟨head, ready⟩ := schedule_stage_public same pc aS aT codeS codeT liveS liveT
  obtain ⟨pathS, arrivalS, grantS, _⟩ := schedule_call_observed base s aS.low aS.high aS.output pc liveS codeS
  obtain ⟨pathT, arrivalT, grantT, _⟩ := schedule_call_observed base t aT.low aT.high aT.output (same.pc.symm.trans pc) liveT codeT
  have args (u : Arm64.State) : decodedEvents scheduleSetup u = stepEvents u.pc u.sp [[]] := rfl
  have setup : decodedEvents scheduleSetup startS = decodedEvents scheduleSetup startT := by rw [args, args, ready.pc, ready.stack]
  have setupSP (u : Arm64.State) : (runDecoded scheduleSetup u).sp = u.sp := by
    simp only [scheduleSetup, runDecoded]
    rfl
  have invoke := prepared_call_public 0x1e4#64 setup ((schedule_setup_values startS).1.trans
    ((congrArg (· + 4#64) ready.pc).trans (schedule_setup_values startT).1.symm))
    ((setupSP startS).trans (ready.stack.trans (setupSP startT).symm))
  have shape (u : Arm64.State) : expandRoundEntry u = runDecoded roundBitsliceCall (expandRoundStaged u) := by
    unfold expandRoundEntry
    rfl
  have called : PublicRegisters [0#5, 1#5, 30#5] (expandRoundEntry s) (expandRoundEntry t) := by
    refine ⟨arrivalS.trans arrivalT.symm, ?_, ?_⟩
    · rw [shape, shape]
      exact (round_call_effect startS).2.2.2.1.trans (ready.stack.trans (round_call_effect startT).2.2.2.1.symm)
    · rw [shape, shape]
      obtain ⟨addressS, modeS, _, _, _, linkS, _⟩ := round_call_effect startS
      obtain ⟨addressT, modeT, _, _, _, linkT, _⟩ := round_call_effect startT
      intro q member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact addressS.trans ((ready.values 0#5 (by decide)).trans addressT.symm)
      · exact modeS.trans ((congrArg (· + 0xdc8#64) ready.pc).trans modeT.symm)
      · exact linkS.trans ((congrArg (· + 8#64) ready.pc).trans linkT.symm)
  have bitCodeS := pathS.keeps_code codeS
  have bitCodeT := pathT.keeps_code codeT
  have middle := bitslice_public_trace called arrivalS aS.literal.toBitsliceReads aT.literal.toBitsliceReads
    (aS.literal.value.trans aT.literal.value.symm) grantS grantT pathS.done_running pathT.done_running bitCodeS bitCodeT
  have bitsS := bitslice_native_observed base _ aS.literal.toBitsliceReads grantS arrivalS pathS.done_running bitCodeS
  have bitsT := bitslice_native_observed base _ aT.literal.toBitsliceReads grantT arrivalT pathT.done_running bitCodeT
  obtain ⟨_, spS, _, cursorS, ordS, idxS, _⟩ := expand_round_effect s aS
  obtain ⟨_, spT, _, cursorT, ordT, idxT, _⟩ := expand_round_effect t aT
  have nextPC : (expandRound s).pc = CtrRoutine.expand.address base + 0xd0#64 := by rw [cursorS, pc, BitVec.add_assoc]; rfl
  have control : PublicRegisters [20#5, 21#5] (expandRound s) (expandRound t) := by
    refine ⟨cursorS.trans ((congrArg (· + 36#64) same.pc).trans cursorT.symm), spS.trans (same.stack.trans spT.symm), ?_⟩
    intro q member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ordS.trans ((same.values 20#5 (by decide)).trans ordT.symm)
    · exact idxS.trans ((same.values 21#5 (by decide)).trans idxT.symm)
  have doneS : (runDecoded scheduleControl (expandRound s)).status = .Running :=
    (write_schedule_round_effect s i indexS aS).2.2.2.2.1.trans liveS
  have doneT : (runDecoded scheduleControl (expandRound t)).status = .Running :=
    (write_schedule_round_effect t i indexT aT).2.2.2.2.1.trans liveT
  have expandedS : CtrCodeLoaded base (expandRound s).mem := by unfold expandRound; exact bitsS.keeps_code bitCodeS
  have expandedT : CtrCodeLoaded base (expandRound t).mem := by unfold expandRound; exact bitsT.keeps_code bitCodeT
  have tail := (observed_fragment_public (routine := .expand) schedule_replay_bound.2.2.2.2 (by decide +kernel)
    (by decide +kernel) control nextPC expandedS expandedT doneS doneT).1
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append head invoke) middle) tail

set_option maxRecDepth 8192 in
theorem schedule_public_trace {base : BitVec 64} {s t : Arm64.State} (n : Nat) (limit : n ≤ 11)
    (same : PublicRegisters [20#5, 21#5] s t) (pc : s.pc = CtrRoutine.expand.address base + 0xac#64)
    (zeroS : s.readReg64 .x21 = 0#64) (zeroT : t.readReg64 .x21 = 0#64)
    (aS : ∀ i < n, ExpandRoundAccess (runScheduleRounds s i)) (aT : ∀ i < n, ExpandRoundAccess (runScheduleRounds t i))
    (apartS : ScheduleDisjoint s) (apartT : ScheduleDisjoint t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : scheduleEvents s n = scheduleEvents t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin 11 := ⟨n, by omega⟩
    let left := runScheduleRounds s n
    let right := runScheduleRounds t n
    have earlierS : ∀ j < n, ExpandRoundAccess (runScheduleRounds s j) := fun j h => aS j (by omega)
    have earlierT : ∀ j < n, ExpandRoundAccess (runScheduleRounds t j) := fun j h => aT j (by omega)
    have head := ih (by omega) earlierS earlierT
    have pathS := schedule_loop_observed base s n (by omega) zeroS earlierS apartS pc liveS codeS
    have pathT := schedule_loop_observed base t n (by omega) zeroT earlierT apartT (same.pc.symm.trans pc) liveT codeT
    obtain ⟨_, _, outS, indexS, spS, _, cursorS⟩ := schedule_rounds_effect s n (by omega) zeroS earlierS apartS
    obtain ⟨_, _, outT, indexT, spT, _, cursorT⟩ := schedule_rounds_effect t n (by omega) zeroT earlierT apartT
    have atLoop : left.pc = CtrRoutine.expand.address base + 0xac#64 := by rw [cursorS, if_neg (by omega : n ≠ 11)]; exact pc
    have stable : PublicRegisters [20#5, 21#5] left right := by
      refine ⟨by simp only [left, right, cursorS, cursorT, same.pc], spS.trans (same.stack.trans spT.symm), ?_⟩
      intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact outS.trans ((same.values 20#5 (by decide)).trans outT.symm)
      · exact indexS.trans indexT.symm
    have tail := schedule_round_public i stable atLoop (aS n (by omega)) (aT n (by omega)) indexS indexT
      pathS.done_running pathT.done_running (pathS.keeps_code codeS) (pathT.keeps_code codeT)
    exact congrArg₂ List.append head tail

end Crypto.AES128CTR.ARM64
