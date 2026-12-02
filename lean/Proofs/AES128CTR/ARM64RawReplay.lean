import Proofs.AES128CTR.ARM64RawLoop
import Proofs.AES128CTR.ARM64SubWordReplay

namespace Crypto.AES128CTR.ARM64

open Crypto.Reference (AES128Key)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append decodedEvents_length)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine run_append stepEvents nextEvent branchEvent)

def rawWordSelectCode : List Arm64.Instr := expansionPreviousCode ++ expansionSelectCode
def rawWordFinishCode : List Arm64.Instr := appendWordCode ++ expandWordControl
def subWordStageCode : List Arm64.Instr := ([expansionRotate] ++ clearSubWordCode) ++ [storeSubWord]

set_option maxRecDepth 8192 in
theorem raw_replay_bound :
    checkStraightLine (routineImage expandInstructions) 0x38 rawWordSelectCode = true ∧
    checkStraightLine (routineImage expandInstructions) 0x48 subWordStageCode = true ∧
    checkStraightLine (routineImage expandInstructions) 0x80 roundConstantCode = true ∧
    checkStraightLine (routineImage expandInstructions) 0x8c rawWordFinishCode = true := by
  decide +kernel

private theorem raw_select_decoded (s : Arm64.State) : runDecoded rawWordSelectCode s = readExpansionWord s := by
  simp only [rawWordSelectCode, readExpansionWord, run_append]

private theorem raw_finish_decoded (s : Arm64.State) : runDecoded rawWordFinishCode s = writeExpansionWord s := by
  simp only [rawWordFinishCode, writeExpansionWord, run_append]

theorem subword_stage_decoded (s : Arm64.State) : runDecoded subWordStageCode s = rotateSubWordEntry s := by
  simp only [subWordStageCode, rotateSubWordEntry, rotateSubWordClear, run_append]

attribute [local irreducible] runDecoded readExpansionWord writeExpansionWord rotateSubWordEntry rotateSubWord executeSubWord

private def rotateWordEvents (s : Arm64.State) : List InstructionObservation :=
  decodedEvents subWordStageCode s ++ subwordEvents (rotateSubWordEntry s)

private def rotatingExpansionEvents (s : Arm64.State) : List InstructionObservation :=
  let selected := readExpansionWord s
  ((decodedEvents rawWordSelectCode s ++ rotateWordEvents selected) ++ decodedEvents roundConstantCode (rotateSubWord selected)) ++
    decodedEvents rawWordFinishCode (injectExpansionConstant s)

def rawWordEvents (s : Arm64.State) : List InstructionObservation :=
  if (s.readReg64 .x21).toNat % 4 = 0 then rotatingExpansionEvents s
  else decodedEvents rawWordSelectCode s ++ decodedEvents rawWordFinishCode (readExpansionWord s)

def rawExpansionEvents (s : Arm64.State) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => rawExpansionEvents s n ++ rawWordEvents (runRawExpansion s n)

def rawWordBudget : Nat := 20 + subwordBudget

theorem raw_word_event_bound (s : Arm64.State) : (rawWordEvents s).length ≤ rawWordBudget := by
  unfold rawWordEvents
  split
  · simp only [rotatingExpansionEvents, rotateWordEvents, List.length_append, decodedEvents_length, subword_event_count]
    change 4 + (6 + subwordBudget) + 3 + 7 ≤ 20 + subwordBudget
    generalize subwordBudget = n
    omega
  · simp only [List.length_append, decodedEvents_length]
    change 11 ≤ 20 + subwordBudget
    exact Nat.le_trans (by decide : 11 ≤ 20) (Nat.le_add_right 20 _)

theorem raw_expansion_event_bound (s : Arm64.State) (n : Nat) : (rawExpansionEvents s n).length ≤ n * rawWordBudget := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [rawExpansionEvents, List.length_append, Nat.succ_mul]
    exact Nat.add_le_add ih (raw_word_event_bound _)

theorem raw_select_replay (base : BitVec 64) (s : Arm64.State) (i : Fin 44)
    (pc : s.pc = CtrRoutine.expand.address base + 0x38#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (readable : s.mem.canRead (expansionWordAddress s - 4#64) 4 = true) :
    let ready := readExpansionWord s
    CtrNativeRun base s (decodedEvents rawWordSelectCode s) ready ∧
      ready.status = .Running ∧ ready.pc = CtrRoutine.expand.address base + (if i.val % 4 = 0 then 0x48#64 else 0x8c#64) := by
  obtain ⟨_, _, _, _, _, _, status, cursor⟩ := read_expansion_word_effect s i index readable
  have running : (runDecoded rawWordSelectCode s).status = .Running := by rw [raw_select_decoded]; exact status.trans live
  have trace := native_observed_fragment (routine := .expand) raw_replay_bound.1 pc loaded running
  rw [raw_select_decoded] at trace
  refine ⟨trace, status.trans live, ?_⟩
  rw [cursor, pc]
  by_cases rotating : i.val % 4 = 0 <;> simp [rotating, BitVec.add_assoc]

private theorem rotate_subword_replay (base : BitVec 64) (s : Arm64.State) (setup : RotateWordAccess s)
    (calls : SubWordAccess (rotateSubWordEntry s))
    (pc : s.pc = CtrRoutine.expand.address base + 0x48#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (rotateWordEvents s) (rotateSubWord s) := by
  let entered := rotateSubWordEntry s
  obtain ⟨_, _, status, cursor, _⟩ := rotate_subword_entry_effect s setup
  have running : (runDecoded subWordStageCode s).status = .Running := by rw [subword_stage_decoded]; exact status.trans live
  have prepare := native_observed_fragment (routine := .expand) raw_replay_bound.2.1 pc loaded running
  rw [subword_stage_decoded] at prepare
  have atCall : entered.pc = CtrRoutine.expand.address base + 0x60#64 := by
    change (rotateSubWordEntry s).pc = _
    rw [cursor, pc, BitVec.add_assoc]
    rfl
  have call := subword_native_observed base entered calls atCall (status.trans live) (prepare.keeps_code loaded)
  unfold rotateSubWord
  exact prepare.append call

private theorem raw_rotating_replay (base : BitVec 64) (s : Arm64.State) (i : Fin 44)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (rotating : i.val % 4 = 0)
    (access : RotatingExpansionAccess s i) (pc : s.pc = CtrRoutine.expand.address base + 0x38#64)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (rotatingExpansionEvents s) (expandRotatingWord s) := by
  let ready := readExpansionWord s
  let rotated := rotateSubWord ready
  let prepared := injectExpansionConstant s
  obtain ⟨select, start, selectedPC⟩ := raw_select_replay base s i pc live loaded index access.previous
  have atRotate : ready.pc = CtrRoutine.expand.address base + 0x48#64 := by
    simpa only [if_pos rotating] using selectedPC
  have subword := rotate_subword_replay base ready access.staging access.calls atRotate start (select.keeps_code loaded)
  have front := select.append subword
  obtain ⟨_, _, subStatus, subPC, _⟩ := rotate_subword_effect ready access.staging access.calls
  have atConstant : rotated.pc = CtrRoutine.expand.address base + 0x80#64 := by
    rw [subPC, atRotate, BitVec.add_assoc]
    rfl
  obtain ⟨_, _, _, _, _, _, constantStatus, constantPC⟩ :=
    round_constant_effect rotated access.aligned access.substitution access.constant
  have active : (runDecoded roundConstantCode rotated).status = .Running := constantStatus.trans (subStatus.trans start)
  have inject := native_observed_fragment (routine := .expand) raw_replay_bound.2.2.1 atConstant (front.keeps_code loaded) active
  have path := front.append inject
  have atWrite : prepared.pc = CtrRoutine.expand.address base + 0x8c#64 := by
    change (runDecoded roundConstantCode rotated).pc = _
    rw [constantPC, atConstant, BitVec.add_assoc]
    rfl
  have done : (runDecoded rawWordFinishCode prepared).status = .Running := by
    rw [raw_finish_decoded]
    exact (rotating_expansion_word_effect s i index rotating access).2.2.2.2.2.1.trans live
  have write := native_observed_fragment (routine := .expand) raw_replay_bound.2.2.2 atWrite (path.keeps_code loaded) done
  rw [raw_finish_decoded] at write
  exact path.append write

theorem raw_word_observed (base : BitVec 64) (s : Arm64.State) (i : Fin 44)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (access : RawWordAccess s i)
    (pc : s.pc = CtrRoutine.expand.address base + 0x38#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (rawWordEvents s) (expandRawWord s) := by
  have natural : (s.readReg64 .x21).toNat = i.val := by
    rw [index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  unfold expandRawWord rawWordEvents
  rw [natural]
  by_cases rotating : i.val % 4 = 0
  · rw [if_pos rotating, if_pos rotating]
    exact raw_rotating_replay base s i index rotating (access.rotates rotating) pc live loaded
  · rw [if_neg rotating, if_neg rotating]
    obtain ⟨previous, older, writable⟩ := access.ordinary rotating
    obtain ⟨select, _, cursor⟩ := raw_select_replay base s i pc live loaded index previous
    have atWrite : (readExpansionWord s).pc = CtrRoutine.expand.address base + 0x8c#64 := by
      simpa only [if_neg rotating] using cursor
    have done : (runDecoded rawWordFinishCode (readExpansionWord s)).status = .Running := by
      rw [raw_finish_decoded]
      exact (ordinary_expansion_word_effect s i index rotating previous older writable).2.2.2.2.2.1.trans live
    have write := native_observed_fragment (routine := .expand) raw_replay_bound.2.2.2 atWrite
      (select.keeps_code loaded) done
    rw [raw_finish_decoded] at write
    exact select.append write

theorem raw_expansion_observed (base : BitVec 64) (s : Arm64.State) (key : AES128Key) (n : Nat) (limit : n ≤ 40)
    (index : s.readReg64 .x21 = 4#64)
    (initial : ∀ i : Fin 44, i.val < 4 → s.mem.read32 (rawWordAddress s i.val) = (initialWords key).getD i.val 0)
    (access : RawExpansionAccess s n) (pc : s.pc = CtrRoutine.expand.address base + 0x38#64)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (rawExpansionEvents s n) (runRawExpansion s n) := by
  induction n with
  | zero => exact .nil _ live
  | succ n ih =>
    let i : Fin 44 := ⟨4 + n, by omega⟩
    let prior := runRawExpansion s n
    have earlier : RawExpansionAccess s n := fun j first before => access j first (by omega)
    have prep := ih (by omega) earlier
    obtain ⟨_, atIndex, _, _, _, status, cursor⟩ := raw_expansion_effect s key n (by omega) index initial earlier
    have grants : RawWordAccess prior i := by
      have step := access i (by change 4 ≤ 4 + n; omega) (by change 4 + n < 4 + (n + 1); omega)
      change RawWordAccess (runRawExpansion s (4 + n - 4)) i at step
      rw [show 4 + n - 4 = n by omega] at step
      exact step
    have atLoop : prior.pc = CtrRoutine.expand.address base + 0x38#64 := by
      rw [cursor, if_neg (by omega : n ≠ 40)]
      exact pc
    have next := raw_word_observed base prior i atIndex grants atLoop (status.trans live) (prep.keeps_code loaded)
    exact prep.append next

theorem raw_expansion_replay (base : BitVec 64) (s : Arm64.State) (key : AES128Key) (n : Nat) (limit : n ≤ 40)
    (index : s.readReg64 .x21 = 4#64)
    (initial : ∀ i : Fin 44, i.val < 4 → s.mem.read32 (rawWordAddress s i.val) = (initialWords key).getD i.val 0)
    (access : RawExpansionAccess s n) (pc : s.pc = CtrRoutine.expand.address base + 0x38#64)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (runRawExpansion s n) :=
  ⟨rawExpansionEvents s n, raw_expansion_observed base s key n limit index initial access pc live loaded⟩

set_option linter.unusedSimpArgs false in
private theorem raw_previous_events (s : Arm64.State)
    (readable : s.mem.canRead (expansionWordAddress s - 4#64) 4 = true) :
    decodedEvents expansionPreviousCode s = stepEvents s.pc s.sp [[], [⟨false, expansionWordAddress s - 4#64, 4⟩]] := by
  have permitted : s.mem.canRead (s.sp + (s.readReg64 (.gpr 21#5) <<< 2) + 18446744073709551612#64) 4 = true := by
    simpa [expansionWordAddress, Arm64.Reg.x21, BitVec.sub_eq_add_neg] using readable
  simp [expansionPreviousCode, expansionWordAddress, decodedEvents, instructionObservation, dataAccesses, stepEvents, nextEvent,
    Arm64.execInstWithSvc, Arm64.execAddSubExt, Arm64.execLdr, Arm64.evalAddSub, Arm64.extendVal, addWithCarry64_add,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x9, Arm64.Reg.x21, Arm64.Memory.readSized,
    permitted, BitVec.sub_eq_add_neg]

private theorem raw_select_public {s t : Arm64.State} (i : Fin 44) (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (idxS : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (idxT : t.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (permS : s.mem.canRead (expansionWordAddress s - 4#64) 4 = true)
    (permT : t.mem.canRead (expansionWordAddress t - 4#64) 4 = true) :
    decodedEvents rawWordSelectCode s = decodedEvents rawWordSelectCode t := by
  have address : expansionWordAddress s = expansionWordAddress t := by unfold expansionWordAddress; rw [idxS, idxT, stack]
  have head : decodedEvents expansionPreviousCode s = decodedEvents expansionPreviousCode t := by
    rw [raw_previous_events s permS, raw_previous_events t permT, pc, stack, address]
  have branch (u : Arm64.State) (index : u.readReg64 .x21 = BitVec.ofNat 64 i.val) :
      decodedEvents expansionSelectCode u = [nextEvent u.pc u.sp [], branchEvent (u.pc + 4#64) u.sp
        (u.pc + (if i.val % 4 = 0 then 8#64 else 76#64))] := by
    have out := expansion_select_effect u i index
    have shape : decodedEvents expansionSelectCode u =
        [nextEvent u.pc u.sp [], ⟨u.pc + 4#64, (runDecoded expansionSelectCode u).pc, u.sp,
          (runDecoded expansionSelectCode u).sp, []⟩] := by
      simp only [expansionSelectCode, runDecoded, decodedEvents]
      rfl
    rw [shape, out.1, out.2.2.2.1]
    rfl
  obtain ⟨_, rS, _, _, _, spS, _, pcS⟩ := expansion_previous_effect s permS
  obtain ⟨_, rT, _, _, _, spT, _, pcT⟩ := expansion_previous_effect t permT
  rw [rawWordSelectCode, decodedEvents_append, decodedEvents_append, head, branch _ (rS.trans idxS), branch _ (rT.trans idxT),
    pcS, pcT, spS, spT, pc, stack]

set_option maxRecDepth 8192 in
private theorem raw_finish_public {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters [21#5] s t) (pc : s.pc = CtrRoutine.expand.address base + 0x8c#64)
    (doneS : (runDecoded rawWordFinishCode s).status = .Running) (doneT : (runDecoded rawWordFinishCode t).status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) :
    decodedEvents rawWordFinishCode s = decodedEvents rawWordFinishCode t := by
  have left := replay_observed_fragment (routine := .expand) raw_replay_bound.2.2.2 pc codeS doneS
  have right := replay_observed_fragment (routine := .expand) raw_replay_bound.2.2.2 (same.pc.symm.trans pc) codeT doneT
  have shape : rawWordFinishCode = .addSubExt .W64 .ADD .x9 .sp .x21 .UXTX 2 :: rawWordFinishCode.drop 1 := rfl
  rw [shape] at left right
  exact (replay_public_after_transfer (outputs := [9#5, 21#5]) left right same (by decide +kernel) (by decide +kernel) (by decide +kernel)).1

set_option maxRecDepth 8192 in
private theorem rotate_subword_public {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters [] s t) (pc : s.pc = CtrRoutine.expand.address base + 0x48#64)
    (stageS : RotateWordAccess s) (stageT : RotateWordAccess t)
    (accessS : SubWordAccess (rotateSubWordEntry s)) (accessT : SubWordAccess (rotateSubWordEntry t))
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : rotateWordEvents s = rotateWordEvents t := by
  obtain ⟨_, _, statusS, cursorS, _⟩ := rotate_subword_entry_effect s stageS
  obtain ⟨_, _, statusT, _, _⟩ := rotate_subword_entry_effect t stageT
  have doneS : (runDecoded subWordStageCode s).status = .Running := by rw [subword_stage_decoded]; exact statusS.trans liveS
  have doneT : (runDecoded subWordStageCode t).status = .Running := by rw [subword_stage_decoded]; exact statusT.trans liveT
  obtain ⟨head, past⟩ := observed_fragment_public (routine := .expand) raw_replay_bound.2.1
    (by decide +kernel) (by decide +kernel) same pc codeS codeT doneS doneT
  have frontS := native_observed_fragment (routine := .expand) raw_replay_bound.2.1 pc codeS doneS
  have frontT := native_observed_fragment (routine := .expand) raw_replay_bound.2.1 (same.pc.symm.trans pc) codeT doneT
  rw [subword_stage_decoded] at frontS frontT
  rw [subword_stage_decoded, subword_stage_decoded] at past
  have atSub : (rotateSubWordEntry s).pc = CtrRoutine.expand.address base + 0x60#64 := by
    rw [cursorS, pc, BitVec.add_assoc]; rfl
  have tail := subword_public_trace past atSub accessS accessT frontS.done_running frontT.done_running
    (frontS.keeps_code codeS) (frontT.keeps_code codeT)
  exact congrArg₂ List.append head tail

set_option linter.unusedSimpArgs false in
private theorem raw_constant_events (s : Arm64.State) (aligned : s.spAligned = true)
    (substitution : s.mem.canRead (subWordBuffer s) 4 = true) (literal : s.mem.canRead (s.readReg64 .x22) 1 = true) :
    decodedEvents roundConstantCode s = stepEvents s.pc s.sp
      [[⟨false, subWordBuffer s, 4⟩], [⟨false, s.readReg64 .x22, 1⟩], []] := by
  simp only [subWordBuffer, Arm64.Reg.x22] at substitution literal
  simp (config := {decide := true}) [roundConstantCode, decodedEvents, instructionObservation, dataAccesses, stepEvents, nextEvent,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.evalLogical, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.Memory.readSized, Arm64.Reg.x9, Arm64.Reg.x22, Arm64.Reg.x23, subWordBuffer, aligned, literal, substitution]

set_option maxRecDepth 8192 in
private theorem raw_rotating_public {base : BitVec 64} {s t : Arm64.State} (i : Fin 44) (rotating : i.val % 4 = 0)
    (same : PublicRegisters [21#5, 22#5] s t) (pc : s.pc = CtrRoutine.expand.address base + 0x38#64)
    (indexS : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (indexT : t.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (aS : RotatingExpansionAccess s i) (aT : RotatingExpansionAccess t i)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : rotatingExpansionEvents s = rotatingExpansionEvents t := by
  let readyS := readExpansionWord s
  let readyT := readExpansionWord t
  let rotatingS := rotateSubWord readyS
  let rotatingT := rotateSubWord readyT
  have head := raw_select_public i same.pc same.stack indexS indexT aS.previous aT.previous
  obtain ⟨left, _, atS⟩ := raw_select_replay base s i pc liveS codeS indexS aS.previous
  obtain ⟨right, _, atT⟩ := raw_select_replay base t i (same.pc.symm.trans pc) liveT codeT indexT aT.previous
  have startS : readyS.pc = CtrRoutine.expand.address base + 0x48#64 := by simpa only [if_pos rotating] using atS
  have startT : readyT.pc = CtrRoutine.expand.address base + 0x48#64 := by simpa only [if_pos rotating] using atT
  obtain ⟨_, countS, rconS, _, _, spS, _, _⟩ := read_expansion_word_effect s i indexS aS.previous
  obtain ⟨_, countT, rconT, _, _, spT, _, _⟩ := read_expansion_word_effect t i indexT aT.previous
  have stage : PublicRegisters [] readyS readyT := ⟨startS.trans startT.symm, spS.trans (same.stack.trans spT.symm), by simp⟩
  have stagedS := left.keeps_code codeS
  have stagedT := right.keeps_code codeT
  have sub := rotate_subword_public stage startS aS.staging aT.staging aS.calls aT.calls left.done_running right.done_running stagedS stagedT
  have rotS := rotate_subword_replay base readyS aS.staging aS.calls startS left.done_running stagedS
  have rotT := rotate_subword_replay base readyT aT.staging aT.calls startT right.done_running stagedT
  obtain ⟨_, rotSpS, _, rotPCS, regsS, _⟩ := rotate_subword_effect readyS aS.staging aS.calls
  obtain ⟨_, rotSpT, _, rotPCT, regsT, _⟩ := rotate_subword_effect readyT aT.staging aT.calls
  have constPCS : rotatingS.pc = CtrRoutine.expand.address base + 0x80#64 := by rw [rotPCS, startS, BitVec.add_assoc]; rfl
  have constPCT : rotatingT.pc = CtrRoutine.expand.address base + 0x80#64 := by rw [rotPCT, startT, BitVec.add_assoc]; rfl
  have constSP := rotSpS.trans (stage.stack.trans rotSpT.symm)
  have ptrS : rotatingS.readReg64 .x22 = s.readReg64 .x22 := (regsS 22 (by decide)).trans rconS
  have ptrT : rotatingT.readReg64 .x22 = t.readReg64 .x22 := (regsT 22 (by decide)).trans rconT
  have address := ptrS.trans ((same.values 22#5 (by decide)).trans ptrT.symm)
  have dataAddress : subWordBuffer rotatingS = subWordBuffer rotatingT := congrArg (· + 176#64) constSP
  have constants : decodedEvents roundConstantCode rotatingS = decodedEvents roundConstantCode rotatingT := by
    rw [raw_constant_events _ aS.aligned aS.substitution aS.constant, raw_constant_events _ aT.aligned aT.substitution aT.constant,
      constPCS, constPCT, constSP, dataAddress, address]
  obtain ⟨_, _, indexReadyS, _, _, constantS, statusS, cursorS⟩ := round_constant_effect rotatingS aS.aligned aS.substitution aS.constant
  obtain ⟨_, _, indexReadyT, _, _, constantT, statusT, cursorT⟩ := round_constant_effect rotatingT aT.aligned aT.substitution aT.constant
  have injectedS := native_observed_fragment (routine := .expand) raw_replay_bound.2.2.1 constPCS
    (rotS.keeps_code stagedS) (statusS.trans rotS.done_running)
  have injectedT := native_observed_fragment (routine := .expand) raw_replay_bound.2.2.1 constPCT
    (rotT.keeps_code stagedT) (statusT.trans rotT.done_running)
  have nextPC : (injectExpansionConstant s).pc = CtrRoutine.expand.address base + 0x8c#64 := by
    unfold injectExpansionConstant
    rw [cursorS, constPCS, BitVec.add_assoc]; rfl
  have ready : PublicRegisters [21#5] (injectExpansionConstant s) (injectExpansionConstant t) := by
    unfold injectExpansionConstant
    refine ⟨cursorS.trans ((congrArg (· + 12#64) (constPCS.trans constPCT.symm)).trans cursorT.symm),
      constantS.trans (constSP.trans constantT.symm), ?_⟩
    intro r member
    simp only [List.mem_singleton] at member
    subst r
    exact (indexReadyS.trans ((regsS 21 (by decide)).trans countS)).trans
      ((same.values 21#5 (by decide)).trans (indexReadyT.trans ((regsT 21 (by decide)).trans countT)).symm)
  have doneS : (runDecoded rawWordFinishCode (injectExpansionConstant s)).status = .Running := by
    rw [raw_finish_decoded]
    exact (rotating_expansion_word_effect s i indexS rotating aS).2.2.2.2.2.1.trans liveS
  have doneT : (runDecoded rawWordFinishCode (injectExpansionConstant t)).status = .Running := by
    rw [raw_finish_decoded]
    exact (rotating_expansion_word_effect t i indexT rotating aT).2.2.2.2.2.1.trans liveT
  have tail := raw_finish_public ready nextPC doneS doneT (injectedS.keeps_code (rotS.keeps_code stagedS))
    (injectedT.keeps_code (rotT.keeps_code stagedT))
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append head sub) constants) tail

set_option maxRecDepth 8192 in
private theorem raw_word_public {base : BitVec 64} {s t : Arm64.State} (i : Fin 44)
    (same : PublicRegisters [21#5, 22#5] s t) (pc : s.pc = CtrRoutine.expand.address base + 0x38#64)
    (indexS : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (indexT : t.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (aS : RawWordAccess s i) (aT : RawWordAccess t i)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : rawWordEvents s = rawWordEvents t := by
  have natural (u : Arm64.State) (index : u.readReg64 .x21 = BitVec.ofNat 64 i.val) : (u.readReg64 .x21).toNat = i.val := by
    rw [index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  unfold rawWordEvents
  rw [natural s indexS, natural t indexT]
  by_cases rotating : i.val % 4 = 0
  · simp only [if_pos rotating]
    exact raw_rotating_public i rotating same pc indexS indexT (aS.rotates rotating) (aT.rotates rotating) liveS liveT codeS codeT
  · simp only [if_neg rotating]
    obtain ⟨previousS, backS, writeS⟩ := aS.ordinary rotating
    obtain ⟨previousT, backT, writeT⟩ := aT.ordinary rotating
    have front := raw_select_public i same.pc same.stack indexS indexT previousS previousT
    obtain ⟨pathS, _, nextS⟩ := raw_select_replay base s i pc liveS codeS indexS previousS
    obtain ⟨pathT, _, nextT⟩ := raw_select_replay base t i (same.pc.symm.trans pc) liveT codeT indexT previousT
    simp only [if_neg rotating] at nextS nextT
    obtain ⟨_, countS, _, _, _, spS, _, _⟩ := read_expansion_word_effect s i indexS previousS
    obtain ⟨_, countT, _, _, _, spT, _, _⟩ := read_expansion_word_effect t i indexT previousT
    have ready : PublicRegisters [21#5] (readExpansionWord s) (readExpansionWord t) := by
      refine ⟨nextS.trans nextT.symm, spS.trans (same.stack.trans spT.symm), ?_⟩
      intro reg member
      simp only [List.mem_singleton] at member
      subst reg
      exact countS.trans ((same.values 21#5 (by decide)).trans countT.symm)
    have doneS : (runDecoded rawWordFinishCode (readExpansionWord s)).status = .Running := by
      rw [raw_finish_decoded]
      exact (ordinary_expansion_word_effect s i indexS rotating previousS backS writeS).2.2.2.2.2.1.trans liveS
    have doneT : (runDecoded rawWordFinishCode (readExpansionWord t)).status = .Running := by
      rw [raw_finish_decoded]
      exact (ordinary_expansion_word_effect t i indexT rotating previousT backT writeT).2.2.2.2.2.1.trans liveT
    exact congrArg₂ List.append front (raw_finish_public ready nextS doneS doneT (pathS.keeps_code codeS) (pathT.keeps_code codeT))

set_option maxRecDepth 8192 in
theorem raw_expansion_public_trace {base : BitVec 64} {s t : Arm64.State} (keyS keyT : AES128Key) (n : Nat) (limit : n ≤ 40)
    (same : PublicRegisters [21#5, 22#5] s t) (pc : s.pc = CtrRoutine.expand.address base + 0x38#64)
    (indexS : s.readReg64 .x21 = 4#64) (indexT : t.readReg64 .x21 = 4#64)
    (initialS : ∀ i : Fin 44, i.val < 4 → s.mem.read32 (rawWordAddress s i.val) = (initialWords keyS).getD i.val 0)
    (initialT : ∀ i : Fin 44, i.val < 4 → t.mem.read32 (rawWordAddress t i.val) = (initialWords keyT).getD i.val 0)
    (aS : RawExpansionAccess s n) (aT : RawExpansionAccess t n)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : rawExpansionEvents s n = rawExpansionEvents t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin 44 := ⟨4 + n, by omega⟩
    let left := runRawExpansion s n
    let right := runRawExpansion t n
    have earlierS : RawExpansionAccess s n := fun j first before => aS j first (by omega)
    have earlierT : RawExpansionAccess t n := fun j first before => aT j first (by omega)
    have head := ih (by omega) earlierS earlierT
    have prepS := raw_expansion_observed base s keyS n (by omega) indexS initialS earlierS pc liveS codeS
    have prepT := raw_expansion_observed base t keyT n (by omega) indexT initialT earlierT (same.pc.symm.trans pc) liveT codeT
    obtain ⟨_, countS, _, ptrS, spS, _, cursorS⟩ := raw_expansion_effect s keyS n (by omega) indexS initialS earlierS
    obtain ⟨_, countT, _, ptrT, spT, _, cursorT⟩ := raw_expansion_effect t keyT n (by omega) indexT initialT earlierT
    have nextPC : left.pc = CtrRoutine.expand.address base + 0x38#64 := by rw [cursorS, if_neg (by omega : n ≠ 40)]; exact pc
    have eqPC : left.pc = right.pc := by simp only [left, right, cursorS, cursorT, same.pc]
    have ready : PublicRegisters [21#5, 22#5] left right := by
      refine ⟨eqPC, spS.trans (same.stack.trans spT.symm), ?_⟩
      intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact countS.trans countT.symm
      · exact ptrS.trans ((congrArg (· + BitVec.ofNat 64 ((n + 3) / 4)) (same.values 22#5 (by decide))).trans ptrT.symm)
    have get (u : Arm64.State) (access : RawExpansionAccess u (n + 1)) : RawWordAccess (runRawExpansion u n) i := by
      have grant := access i (by change 4 ≤ 4 + n; omega) (by change 4 + n < 4 + (n + 1); omega)
      change RawWordAccess (runRawExpansion u (4 + n - 4)) i at grant
      rw [show 4 + n - 4 = n by omega] at grant
      exact grant
    have tail := raw_word_public i ready nextPC countS countT (get s aS) (get t aT) prepS.done_running prepT.done_running
      (prepS.keeps_code codeS) (prepT.keeps_code codeT)
    exact congrArg₂ List.append head tail

end Crypto.AES128CTR.ARM64
