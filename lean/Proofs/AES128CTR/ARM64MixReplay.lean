import Proofs.AES128CTR.ARM64MixColumnsReplay
import Proofs.AES128CTR.ARM64MixRowsReplay
import Proofs.AES128CTR.ARM64RoundKeyReplay
import Proofs.AES128CTR.ARM64MixExecution

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append decodedEvents_length)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine run_append subImm addImm
  reserveLocals reserve_locals releaseLocals release_locals)

def mixEnterCode : List Arm64.Instr := ([subImm .sp .sp 64#12] ++ loadRowMasksCode) ++ [clearMixIndex]

set_option maxRecDepth 8192 in
theorem mix_native_bound :
    checkStraightLine (routineImage mixInstructions) 4 mixEnterCode = true ∧
    checkStraightLine (routineImage mixInstructions) 0x12c [clearMixIndex] = true ∧
    checkStraightLine (routineImage mixInstructions) 0x14c mixReturnCode = true := by
  decide +kernel

private theorem mix_entry_decode (s : Arm64.State) : runDecoded mixEnterCode s = mixEntry s := by
  simp only [mixEnterCode, run_append, mixEntry, clearIndex]

attribute [local irreducible] runDecoded runMixRows completeMixColumns clearIndex runMixRound

private def mixRoundColumns (s : Arm64.State) := completeMixColumns (runMixRows s 8)
private def mixRoundKey (s : Arm64.State) := clearIndex (mixRoundColumns s)

def mixRoundEvents (s : Arm64.State) : List InstructionObservation :=
  ((mixRowsEvents s 8 ++ mixColumnEvents (runMixRows s 8)) ++ decodedEvents [clearMixIndex] (mixRoundColumns s)) ++
    roundKeyEvents .round (mixRoundKey s) 8

def mixEvents (s : Arm64.State) : List InstructionObservation :=
  (decodedEvents mixEnterCode s ++ mixRoundEvents (mixEntry s)) ++
    decodedEvents mixReturnCode (runMixRound (mixEntry s))

set_option maxHeartbeats 900000 in
theorem mix_event_bound (s : Arm64.State) : (mixEvents s).length ≤ 358 := by
  have rows := mix_rows_event_bound (mixEntry s) 8
  have columns := mix_column_event_bound (runMixRows (mixEntry s) 8)
  have total := Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add rows columns) 1) 56) 6
  simp only [mixEvents, mixRoundEvents, List.length_append, decodedEvents_length, round_key_event_count,
    show mixEnterCode.length = 6 by rfl, show mixReturnCode.length = 3 by rfl, List.length_singleton]
  exact Nat.add_le_add_right total 3

private structure MixRoundReplay (base : BitVec 64) (s : Arm64.State) : Prop where
  rows : CtrNativeRun base s (mixRowsEvents s 8) (runMixRows s 8)
  columns : CtrNativeRun base (runMixRows s 8) (mixColumnEvents (runMixRows s 8)) (mixRoundColumns s)
  reset : CtrNativeRun base (mixRoundColumns s) (decodedEvents [clearMixIndex] (mixRoundColumns s)) (mixRoundKey s)
  columnsPC : (runMixRows s 8).pc = CtrRoutine.mix.address base + 0x9c#64
  resetPC : (mixRoundColumns s).pc = CtrRoutine.mix.address base + 0x12c#64
  keyPC : (mixRoundKey s).pc = CtrRoutine.mix.address base + 0x130#64
  keyZero : roundKeyOffset .round (mixRoundKey s) = 0#64
  keyAccess : RoundKeyAccess .round (mixRoundKey s)

private theorem mix_round_path (base : BitVec 64) (s : Arm64.State) (access : MixRoundAccess s)
    (zero : mixRowIndex s = 0#64) (pc : s.pc = CtrRoutine.mix.address base + 0x1c#64)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    MixRoundReplay base s := by
  let rows := runMixRows s 8
  let cols := completeMixColumns rows
  let ready := clearIndex cols
  have initial := run_mix_rows_observed base s access.toMixLoopAccess zero 8 (by decide) pc live loaded
  obtain ⟨_, _, rowFrame, rowPC⟩ := run_mix_rows_effect s access.toMixLoopAccess zero 8 (by decide)
  have atColumns : rows.pc = CtrRoutine.mix.address base + 0x9c#64 := by
    rw [rowPC, if_pos rfl, pc, BitVec.add_assoc]
    rfl
  have read (columns : mixColumnMode rows = true) : ColumnReads rows := by
    refine ⟨?_, ?_, ?_⟩
    · unfold Arm64.State.spAligned
      rw [rowFrame.stack]
      exact access.aligned
    · intro i
      rw [rowFrame.buffer]
      exact initial.keeps_read _ _ (access.dataRead i)
    · intro i
      rw [rowFrame.stack]
      exact initial.keeps_read _ _ (access.scratchRead (rowFrame.mode.symm.trans columns) i)
  have write (i : Fin 8) : rows.mem.canWrite (planeAddress (mixBuffer rows) i) 8 = true := by
    rw [rowFrame.buffer, initial.keeps_write]
    exact access.dataWrite i
  have columns := complete_mix_columns_observed base rows atColumns (rowFrame.status.trans live)
    (initial.keeps_code loaded) read write
  obtain ⟨_, colDest, colKey, _, _, _, colStatus, colPC⟩ := complete_mix_columns_effect rows read write
  have atReset : cols.pc = CtrRoutine.mix.address base + 0x12c#64 := by
    rw [colPC, atColumns, BitVec.add_assoc]
    rfl
  have path := initial.append columns
  have running : ready.status = .Running := by
    change (clearIndex cols).status = _
    rw [clear_index_effect]
    exact colStatus.trans (rowFrame.status.trans live)
  have resetEq : runDecoded [clearMixIndex] cols = ready := by unfold ready clearIndex; rfl
  have resetRuns : (runDecoded [clearMixIndex] cols).status = .Running := by rw [resetEq]; exact running
  have reset := native_observed_fragment (routine := .mix) mix_native_bound.2.1 atReset (path.keeps_code loaded) resetRuns
  rw [resetEq] at reset
  have all := path.append reset
  have readyDest : roundKeyStateBase .round ready = mixBuffer s := by
    change roundKeyStateBase .round (clearIndex cols) = _
    rw [clear_index_effect]
    exact colDest.trans rowFrame.buffer
  have readyKey : roundKeyBase .round ready = mixKeyBuffer s := by
    change roundKeyBase .round (clearIndex cols) = _
    rw [clear_index_effect]
    exact colKey.trans (congrFun rowFrame.regs 1)
  have readyZero : roundKeyOffset .round ready = 0#64 := by
    change roundKeyOffset .round (clearIndex cols) = _
    rw [clear_index_effect]
    rfl
  have atKey : ready.pc = CtrRoutine.mix.address base + 0x130#64 := by
    change (clearIndex cols).pc = _
    rw [clear_index_effect]
    change cols.pc + 4#64 = _
    rw [atReset, BitVec.add_assoc]
    rfl
  have grants : RoundKeyAccess .round ready := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      rw [readyDest]
      exact all.keeps_read _ _ (access.dataRead i)
    · intro i
      rw [readyKey]
      exact all.keeps_read _ _ (access.keyRead i)
    · intro i
      rw [readyDest]
      exact (all.keeps_write _ _).trans (access.dataWrite i)
    · intro i j
      rw [readyDest, readyKey]
      exact access.keyOutsideData i j
  exact ⟨initial, columns, reset, atColumns, atReset, atKey, readyZero, grants⟩

private theorem mix_done_running {base : BitVec 64} {s t : Arm64.State} {events : List InstructionObservation}
    (path : CtrNativeRun base s events t) : t.status = .Running := by
  induction path <;> assumption

theorem mix_round_observed (base : BitVec 64) (s : Arm64.State) (access : MixRoundAccess s)
    (zero : mixRowIndex s = 0#64) (pc : s.pc = CtrRoutine.mix.address base + 0x1c#64)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (mixRoundEvents s) (runMixRound s) := by
  have p := mix_round_path base s access zero pc live loaded
  have run := (p.rows.append p.columns).append p.reset
  have key := apply_round_key_observed base .round (mixRoundKey s) 8 (by decide) p.keyPC
    (mix_done_running run) (run.keeps_code loaded) p.keyZero p.keyAccess
  unfold runMixRound
  exact run.append key

theorem mix_native_observed (base : BitVec 64) (s : Arm64.State) (access : MixAccess s)
    (pc : s.pc = CtrRoutine.mix.address base + 4#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (mixEvents s) (executeMix s) := by
  let entered := mixEntry s
  obtain ⟨_, _, _, status, cursor, zero, _⟩ := mix_entry_effect s access.masks
  have entry : s.pc = CtrRoutine.mix.address base + BitVec.ofNat 64 4 := pc
  have ready : (runDecoded mixEnterCode s).status = .Running := by rw [mix_entry_decode, status]; exact live
  have front := native_observed_fragment (routine := .mix) mix_native_bound.1 entry loaded ready
  rw [mix_entry_decode] at front
  have atRows : entered.pc = CtrRoutine.mix.address base + 0x1c#64 := by rw [cursor, pc, BitVec.add_assoc]; rfl
  have fitted := mix_entry_grants s access
  have round := mix_round_observed base entered fitted zero atRows (status.trans live) (front.keeps_code loaded)
  let out := runMixRound entered
  obtain ⟨_, _, _, atReturn, _⟩ := mix_round_effect entered fitted zero
  have retPC : out.pc = CtrRoutine.mix.address base + 0x14c#64 := by
    rw [atReturn, atRows, BitVec.add_assoc]
    rfl
  have path := front.append round
  have running : (runDecoded mixReturnCode out).status = .Running := (mix_execution_effect s access).2.2.1.trans live
  have ret := native_observed_fragment (routine := .mix) mix_native_bound.2.2 retPC (path.keeps_code loaded) running
  exact path.append ret

theorem mix_native_replay (base : BitVec 64) (s : Arm64.State) (access : MixAccess s)
    (pc : s.pc = CtrRoutine.mix.address base + 4#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (executeMix s) :=
  ⟨mixEvents s, mix_native_observed base s access pc live loaded⟩

set_option maxRecDepth 8192 in
private theorem mix_round_public_trace {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters mixRowPublicRegisters s t) (pc : s.pc = CtrRoutine.mix.address base + 0x1c#64)
    (accessS : MixRoundAccess s) (accessT : MixRoundAccess t) (zeroS : mixRowIndex s = 0#64) (zeroT : mixRowIndex t = 0#64)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) :
    mixRoundEvents s = mixRoundEvents t ∧ PublicRegisters RoundKeySite.round.publicRegisters (runMixRound s) (runMixRound t) := by
  have pathS := mix_round_path base s accessS zeroS pc liveS codeS
  have pathT := mix_round_path base t accessT zeroT (same.pc.symm.trans pc) liveT codeT
  obtain ⟨rows, publicRows⟩ := mix_rows_public_trace 8 (by decide) same pc accessS.toMixLoopAccess accessT.toMixLoopAccess
    zeroS zeroT liveS liveT codeS codeT
  have rowCodeS := pathS.rows.keeps_code codeS
  have rowCodeT := pathT.rows.keeps_code codeT
  obtain ⟨columns, publicColumns⟩ := mix_columns_public_trace (publicRows.restrict (by decide +kernel)) pathS.columnsPC
    (mix_done_running pathS.rows) (mix_done_running pathT.rows) rowCodeS rowCodeT
    (mix_done_running pathS.columns) (mix_done_running pathT.columns)
  have colCodeS := pathS.columns.keeps_code rowCodeS
  have colCodeT := pathT.columns.keeps_code rowCodeT
  have keyState (u : Arm64.State) : runDecoded [clearMixIndex] (mixRoundColumns u) = mixRoundKey u := by
    unfold mixRoundKey clearIndex
    rfl
  have resetLiveS : (runDecoded [clearMixIndex] (mixRoundColumns s)).status = .Running := by
    rw [keyState]; exact mix_done_running pathS.reset
  have resetLiveT : (runDecoded [clearMixIndex] (mixRoundColumns t)).status = .Running := by
    rw [keyState]; exact mix_done_running pathT.reset
  have resetS := replay_observed_fragment (routine := .mix) mix_native_bound.2.1 pathS.resetPC colCodeS
    resetLiveS
  have resetT := replay_observed_fragment (routine := .mix) mix_native_bound.2.1 pathT.resetPC colCodeT
    resetLiveT
  obtain ⟨reset, publicKey⟩ := replay_public_after_transfer (outputs := RoundKeySite.round.publicRegisters) resetS resetT
    publicColumns (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [keyState, keyState] at publicKey
  obtain ⟨keys, out⟩ := round_key_public_trace .round 8 (by decide) publicKey pathS.keyPC
    (mix_done_running pathS.reset) (mix_done_running pathT.reset) (pathS.reset.keeps_code colCodeS)
    (pathT.reset.keeps_code colCodeT) pathS.keyZero pathT.keyZero pathS.keyAccess pathT.keyAccess
  unfold runMixRound
  exact ⟨congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append rows columns) reset) keys, out⟩

private theorem mix_reserve_trace {s t : Arm64.State} (same : PublicRegisters mixPublicRegisters s t) :
    decodedEvents [subImm .sp .sp 64#12] s = decodedEvents [subImm .sp .sp 64#12] t := by
  have effect (u : Arm64.State) : Arm64.execInstWithSvc Arm64.noSyscalls (subImm .sp .sp 64#12) u =
      reserveLocals u 64#12 := reserve_locals u _
  simp only [decodedEvents, instructionObservation, effect]
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp - 64#64, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp - 64#64, []⟩]
  rw [same.pc, same.stack]

set_option maxRecDepth 8192 in
private theorem mix_entry_public {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters mixPublicRegisters s t) (pc : s.pc = CtrRoutine.mix.address base + 4#64)
    (accessS : MixAccess s) (accessT : MixAccess t) (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) :
    decodedEvents mixEnterCode s = decodedEvents mixEnterCode t ∧ PublicRegisters mixRowPublicRegisters (mixEntry s) (mixEntry t) := by
  let reservedS := reserveLocals s 64#12
  let reservedT := reserveLocals t 64#12
  have reserved : PublicRegisters mixPublicRegisters reservedS reservedT :=
    ⟨congrArg (· + 4#64) same.pc, congrArg (· - 64#64) same.stack, same.values⟩
  have waitPC : reservedS.pc = CtrRoutine.mix.address base + BitVec.ofNat 64 8 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have code : mixEnterCode = [subImm .sp .sp 64#12] ++ (loadRowMasksCode ++ [clearMixIndex]) := by rfl
  have setup (u : Arm64.State) : runDecoded [subImm .sp .sp 64#12] u = reserveLocals u 64#12 := by
    simp only [runDecoded]
    exact reserve_locals u _
  have shape (u : Arm64.State) : runDecoded (loadRowMasksCode ++ [clearMixIndex]) (reserveLocals u 64#12) = mixEntry u := by
    rw [← mix_entry_decode, code, run_append [subImm .sp .sp 64#12], setup]
  have startS : (runDecoded (loadRowMasksCode ++ [clearMixIndex]) reservedS).status = .Running := by
    rw [shape, (mix_entry_effect s accessS.masks).2.2.2.1]; exact liveS
  have startT : (runDecoded (loadRowMasksCode ++ [clearMixIndex]) reservedT).status = .Running := by
    rw [shape, (mix_entry_effect t accessT.masks).2.2.2.1]; exact liveT
  have bound : checkStraightLine (routineImage mixInstructions) 8 (loadRowMasksCode ++ [clearMixIndex]) = true := by decide +kernel
  have left := replay_observed_fragment (routine := .mix) bound waitPC codeS startS
  have right := replay_observed_fragment (routine := .mix) bound (reserved.pc.symm.trans waitPC) codeT startT
  have masks : loadRowMasksCode ++ [clearMixIndex] = .adr false .x9 0x230#64 :: ((loadRowMasksCode ++ [clearMixIndex]).drop 1) := rfl
  rw [masks] at left right
  obtain ⟨body, out⟩ := replay_public_after_transfer (outputs := 9#5 :: mixPublicRegisters) left right reserved
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have factsS := mix_entry_effect s accessS.masks
  have factsT := mix_entry_effect t accessT.masks
  have zero : mixRowIndex (mixEntry s) = mixRowIndex (mixEntry t) := factsS.2.2.2.2.2.1.trans factsT.2.2.2.2.2.1.symm
  have result : PublicRegisters (9#5 :: mixPublicRegisters) (mixEntry s) (mixEntry t) := by
    rw [← shape s, ← shape t, masks]
    exact out
  refine ⟨?_, ⟨result.pc, result.stack, ?_⟩⟩
  · rw [code, decodedEvents_append [subImm .sp .sp 64#12], decodedEvents_append [subImm .sp .sp 64#12], setup, setup,
      mix_reserve_trace same, masks]
    rw [show decodedEvents (.adr false .x9 0x230#64 :: (loadRowMasksCode ++ [clearMixIndex]).drop 1) reservedS =
      decodedEvents (.adr false .x9 0x230#64 :: (loadRowMasksCode ++ [clearMixIndex]).drop 1) reservedT from body]
  · intro r member
    simp only [mixRowPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact result.values 0#5 (by decide +kernel)
    · exact result.values 1#5 (by decide +kernel)
    · exact result.values 2#5 (by decide +kernel)
    · exact zero
    · exact result.values 30#5 (by decide +kernel)

private theorem mix_return_public {s t : Arm64.State} (same : PublicRegisters RoundKeySite.round.publicRegisters s t) :
    decodedEvents mixReturnCode s = decodedEvents mixReturnCode t := by
  have release (u : Arm64.State) : Arm64.execInstWithSvc Arm64.noSyscalls (addImm .sp .sp 64#12) u =
      releaseLocals u 64#12 := release_locals u _
  have success (u : Arm64.State) : Arm64.execInstWithSvc Arm64.noSyscalls mixSuccess u =
      (u.writeReg64 .x0 0#64).advancePC := by simpa only [runDecoded] using mix_success_effect u
  simp only [mixReturnCode, decodedEvents, instructionObservation, success, release]
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
      ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp + 64#64, []⟩,
      ⟨s.pc + 4#64 + 4#64, s.readReg64 .lr, s.sp + 64#64, s.sp + 64#64, []⟩] :
      List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩,
     ⟨t.pc + 4#64, t.pc + 4#64 + 4#64, t.sp, t.sp + 64#64, []⟩,
     ⟨t.pc + 4#64 + 4#64, t.readReg64 .lr, t.sp + 64#64, t.sp + 64#64, []⟩]
  rw [same.pc, same.stack, show s.readReg64 .lr = t.readReg64 .lr from same.values 30#5 (by decide +kernel)]

set_option maxRecDepth 8192 in
theorem mix_public_trace {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters [0#5, 1#5, 2#5, 30#5] s t) (pc : s.pc = CtrRoutine.mix.address base + 4#64)
    (accessS : MixAccess s) (accessT : MixAccess t) (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : mixEvents s = mixEvents t := by
  obtain ⟨front, prepared⟩ := mix_entry_public same pc accessS accessT liveS liveT codeS codeT
  obtain ⟨_, memS, _, statusS, cursorS, zeroS, _⟩ := mix_entry_effect s accessS.masks
  obtain ⟨_, memT, _, statusT, _, zeroT, _⟩ := mix_entry_effect t accessT.masks
  have atRows := show (mixEntry s).pc = CtrRoutine.mix.address base + 0x1c#64 by
    rw [cursorS, pc, BitVec.add_assoc]; rfl
  obtain ⟨body, finished⟩ := mix_round_public_trace prepared atRows (mix_entry_grants s accessS) (mix_entry_grants t accessT)
    zeroS zeroT (statusS.trans liveS) (statusT.trans liveT) (memS ▸ codeS) (memT ▸ codeT)
  exact congrArg₂ List.append (congrArg₂ List.append front body) (mix_return_public finished)

end Crypto.AES128CTR.ARM64
