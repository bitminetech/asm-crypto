import Proofs.AES128CTR.ARM64MixLoop
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine run_append)

def mixRowStartCode : List Arm64.Instr := ([loadMixRow] ++ shiftRowsCode) ++ [skipMixColumns]
def mixRowColumnsCode : List Arm64.Instr := (middleColumnsCode ++ [saveMixScratch]) ++ [saveMixRow]

set_option maxRecDepth 8192 in
theorem mix_rows_replay_bound :
    checkStraightLine (routineImage mixInstructions) 0x18 mixRowStartCode = true ∧
    checkStraightLine (routineImage mixInstructions) 0x54 mixRowColumnsCode = true ∧
    checkStraightLine (routineImage mixInstructions) 0x88 [saveMixRow] = true ∧
    checkStraightLine (routineImage mixInstructions) 0x8c mixRowControl = true := by
  decide +kernel

private def rowSelected (s : Arm64.State) : Arm64.State :=
  runDecoded [skipMixColumns] (runDecoded shiftRowsCode (runDecoded [loadMixRow] s))

def mixRowEvents (s : Arm64.State) : List InstructionObservation :=
  decodedEvents mixRowStartCode s ++
    decodedEvents (if mixColumnMode s then mixRowColumnsCode else [saveMixRow]) (rowSelected s)

def mixIterationEvents (s : Arm64.State) : List InstructionObservation :=
  mixRowEvents s ++ decodedEvents mixRowControl (runMixRow s)

def mixRowsEvents (s : Arm64.State) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => mixRowsEvents s n ++ mixIterationEvents (runMixRows s n)

def mixRowPublicRegisters : List (BitVec 5) := [0#5, 1#5, 2#5, 10#5, 30#5]

theorem mix_rows_event_bound (s : Arm64.State) (n : Nat) : (mixRowsEvents s n).length ≤ 32 * n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have step (state : Arm64.State) : (mixIterationEvents state).length ≤ 32 := by
      unfold mixIterationEvents mixRowEvents
      split <;> simp only [List.length_append, decodedEvents_length] <;> decide +kernel
    simp only [mixRowsEvents, List.length_append, Nat.mul_succ]
    exact Nat.add_le_add ih (step _)

attribute [local irreducible] runDecoded shiftRowsCode middleColumnsCode runMixRow mixIteration

private theorem row_select_native (base : BitVec 64) (s : Arm64.State) (access : MixRowAccess s)
    (pc : s.pc = CtrRoutine.mix.address base + 0x18#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    let out := rowSelected s
    CtrNativeRun base s (decodedEvents mixRowStartCode s) out ∧
      out.pc = CtrRoutine.mix.address base + (if mixColumnMode s then 0x54#64 else 0x88#64) := by
  let first := runDecoded [loadMixRow] s
  let shifted := runDecoded shiftRowsCode first
  obtain ⟨_, loadFrame, _, loadPC⟩ := load_row_effect s access.read
  obtain ⟨_, _, _, _, shiftPC⟩ := shift_rows_effect first (loadFrame.masks access.masks)
  obtain ⟨branchPC, branchFrame, _, _⟩ := mix_branch_effect shifted
  have preserved := loadFrame.trans (shift_middle_frames first).1
  have running : (rowSelected s).status = .Running := (preserved.trans branchFrame).status.trans live
  have code : runDecoded mixRowStartCode s = rowSelected s := by
    simp only [mixRowStartCode, rowSelected, run_append]
  have trace := native_observed_fragment (routine := .mix) mix_rows_replay_bound.1 pc loaded (code ▸ running)
  rw [code] at trace
  refine ⟨trace, ?_⟩
  change (runDecoded [skipMixColumns] shifted).pc = _
  rw [branchPC, preserved.values.2.2, shiftPC, loadPC, pc]
  by_cases mode : mixColumnMode s = true <;> simp [mode, BitVec.add_assoc]

private theorem row_with_columns (s : Arm64.State) (mode : mixColumnMode s = true) :
    runMixRow s = runDecoded mixRowColumnsCode (rowSelected s) := by
  unfold runMixRow
  simp only [mode, if_true, mixRowColumnsCode, rowSelected, run_append]

private theorem row_without_columns (s : Arm64.State) (mode : mixColumnMode s ≠ true) :
    runMixRow s = runDecoded [saveMixRow] (rowSelected s) := by
  unfold runMixRow
  simp only [if_neg mode, rowSelected]

private theorem mix_row_observed (base : BitVec 64) (s : Arm64.State) (access : MixRowAccess s)
    (pc : s.pc = CtrRoutine.mix.address base + 0x18#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (mixRowEvents s) (runMixRow s) := by
  let selected := rowSelected s
  obtain ⟨front, cursor⟩ := row_select_native base s access pc live loaded
  have done : (runMixRow s).status = .Running := (mix_row_effect s access).2.1.status.trans live
  by_cases mode : mixColumnMode s = true
  · have atTail : selected.pc = CtrRoutine.mix.address base + 0x54#64 := by simpa only [mode, if_true] using cursor
    have path := row_with_columns s mode
    rw [path] at done ⊢
    have after := native_observed_fragment (routine := .mix) mix_rows_replay_bound.2.1 atTail (front.keeps_code loaded) done
    simpa only [mixRowEvents, if_pos mode] using front.append after
  · have atTail : selected.pc = CtrRoutine.mix.address base + 0x88#64 := by simpa only [if_neg mode] using cursor
    have path := row_without_columns s mode
    rw [path] at done ⊢
    have after := native_observed_fragment (routine := .mix) mix_rows_replay_bound.2.2.1 atTail (front.keeps_code loaded) done
    simpa only [mixRowEvents, if_neg mode] using front.append after

private theorem mix_iteration_observed (base : BitVec 64) (s : Arm64.State) (i : Fin 8)
    (access : MixRowAccess s) (index : mixRowIndex s = BitVec.ofNat 64 (8 * i.val))
    (pc : s.pc = CtrRoutine.mix.address base + 0x18#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (mixIterationEvents s) (mixIteration s) := by
  have row := mix_row_observed base s access pc live loaded
  obtain ⟨_, _, cursor⟩ := mix_row_effect s access
  have atControl : (runMixRow s).pc = CtrRoutine.mix.address base + 0x8c#64 := by
    rw [cursor, pc, BitVec.add_assoc]
    rfl
  have done : (mixIteration s).status = .Running := (mix_iteration_effect s i index access).2.2.1.status.trans live
  unfold mixIteration at done ⊢
  have control := native_observed_fragment (routine := .mix) mix_rows_replay_bound.2.2.2 atControl (row.keeps_code loaded) done
  exact row.append control

private theorem mix_row_grants {base : BitVec 64} {s prior : Arm64.State} {events : List InstructionObservation}
    (front : CtrNativeRun base s events prior) (access : MixLoopAccess s) (i : Fin 8)
    (index : mixRowIndex prior = BitVec.ofNat 64 (8 * i.val)) (frame : MixLoopFrame s prior) : MixRowAccess prior := by
  have addr : mixRowAddress prior = planeAddress (mixBuffer s) i := by rw [mixRowAddress, frame.buffer, index]; rfl
  have scratch : mixRowScratch prior = planeAddress s.sp i := by rw [mixRowScratch, frame.stack, index]; rfl
  refine ⟨frame.masks access.masks, ?_, ?_, ?_, ?_⟩
  · unfold Arm64.State.spAligned
    rw [frame.stack]
    exact access.aligned
  · rw [addr]
    exact front.keeps_read _ _ (access.dataRead i)
  · rw [addr, front.keeps_write]
    exact access.dataWrite i
  · intro mode
    rw [scratch, front.keeps_write]
    exact access.scratchWrite (frame.mode.symm.trans mode) i

theorem run_mix_rows_observed (base : BitVec 64) (s : Arm64.State) (access : MixLoopAccess s) (zero : mixRowIndex s = 0#64)
    (count : Nat) (bound : count ≤ 8) (pc : s.pc = CtrRoutine.mix.address base + 0x18#64)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (mixRowsEvents s count) (runMixRows s count) := by
  induction count with
  | zero => exact .nil _ live
  | succ n ih =>
    let i : Fin 8 := ⟨n, by omega⟩
    let prior := runMixRows s n
    have front := ih (by omega)
    obtain ⟨_, index, frame, cursor⟩ := run_mix_rows_effect s access zero n (by omega)
    have location : prior.pc = CtrRoutine.mix.address base + 0x18#64 := by
      rw [cursor, if_neg (by omega : n ≠ 8)]
      exact pc
    have grants := mix_row_grants front access i index frame
    have replay := mix_iteration_observed base prior i grants index location (frame.status.trans live)
      (front.keeps_code loaded)
    exact front.append replay

theorem run_mix_rows_replay (base : BitVec 64) (s : Arm64.State) (access : MixLoopAccess s) (zero : mixRowIndex s = 0#64)
    (count : Nat) (bound : count ≤ 8) (pc : s.pc = CtrRoutine.mix.address base + 0x18#64)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (runMixRows s count) :=
  ⟨mixRowsEvents s count, run_mix_rows_observed base s access zero count bound pc live loaded⟩

set_option maxRecDepth 8192 in
private theorem mix_row_public {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters mixRowPublicRegisters s t) (pc : s.pc = CtrRoutine.mix.address base + 0x18#64)
    (accessS : MixRowAccess s) (accessT : MixRowAccess t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) :
    mixRowEvents s = mixRowEvents t ∧ PublicRegisters mixRowPublicRegisters (runMixRow s) (runMixRow t) := by
  obtain ⟨startS, branchPC⟩ := row_select_native base s accessS pc liveS codeS
  obtain ⟨startT, _⟩ := row_select_native base t accessT (same.pc.symm.trans pc) liveT codeT
  have running {a b : Arm64.State} {events : List InstructionObservation} (path : CtrNativeRun base a events b) :
      b.status = .Running := by induction path <;> assumption
  have startDecode (u : Arm64.State) : runDecoded mixRowStartCode u = rowSelected u := by
    simp only [mixRowStartCode, rowSelected, run_append]
  obtain ⟨head, prepared⟩ := observed_fragment_public (routine := .mix) mix_rows_replay_bound.1
    (by decide +kernel) (by decide +kernel) same pc codeS codeT
    (startDecode s ▸ running startS) (startDecode t ▸ running startT)
  rw [startDecode, startDecode] at prepared
  have nextS := startS.keeps_code codeS
  have nextT := startT.keeps_code codeT
  have mode : mixColumnMode s = mixColumnMode t := by
    unfold mixColumnMode
    rw [show s.readReg64 .x2 = t.readReg64 .x2 from same.values 2#5 (by decide +kernel)]
  have completedS := (mix_row_effect s accessS).2.1.status.trans liveS
  have completedT := (mix_row_effect t accessT).2.1.status.trans liveT
  by_cases columns : mixColumnMode s = true
  · have active := mode.symm.trans columns
    have atTail : (rowSelected s).pc = CtrRoutine.mix.address base + 0x54#64 := by simpa only [columns, if_true] using branchPC
    rw [row_with_columns s columns] at completedS ⊢
    rw [row_with_columns t active] at completedT ⊢
    obtain ⟨tail, done⟩ := observed_fragment_public (routine := .mix) mix_rows_replay_bound.2.1
      (by decide +kernel) (by decide +kernel) prepared atTail nextS nextT completedS completedT
    exact ⟨by simpa only [mixRowEvents, if_pos columns, if_pos active] using congrArg₂ List.append head tail, done⟩
  · have inactive : mixColumnMode t ≠ true := mode ▸ columns
    have atTail : (rowSelected s).pc = CtrRoutine.mix.address base + 0x88#64 := by simpa only [if_neg columns] using branchPC
    rw [row_without_columns s columns] at completedS ⊢
    rw [row_without_columns t inactive] at completedT ⊢
    obtain ⟨tail, done⟩ := observed_fragment_public (routine := .mix) mix_rows_replay_bound.2.2.1
      (by decide +kernel) (by decide +kernel) prepared atTail nextS nextT completedS completedT
    exact ⟨by simpa only [mixRowEvents, if_neg columns, if_neg inactive] using congrArg₂ List.append head tail, done⟩

set_option maxRecDepth 8192 in
private theorem mix_iteration_public {base : BitVec 64} {s t : Arm64.State} (i : Fin 8)
    (same : PublicRegisters mixRowPublicRegisters s t) (pc : s.pc = CtrRoutine.mix.address base + 0x18#64)
    (accessS : MixRowAccess s) (accessT : MixRowAccess t)
    (indexS : mixRowIndex s = BitVec.ofNat 64 (8 * i.val)) (indexT : mixRowIndex t = BitVec.ofNat 64 (8 * i.val))
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) :
    mixIterationEvents s = mixIterationEvents t ∧ PublicRegisters mixRowPublicRegisters (mixIteration s) (mixIteration t) := by
  obtain ⟨head, next⟩ := mix_row_public same pc accessS accessT liveS liveT codeS codeT
  have rowS := mix_row_observed base s accessS pc liveS codeS
  have rowT := mix_row_observed base t accessT (same.pc.symm.trans pc) liveT codeT
  have cursor := (mix_row_effect s accessS).2.2
  have atControl : (runMixRow s).pc = CtrRoutine.mix.address base + 0x8c#64 := by rw [cursor, pc, BitVec.add_assoc]; rfl
  have doneS : (mixIteration s).status = .Running := (mix_iteration_effect s i indexS accessS).2.2.1.status.trans liveS
  have doneT : (mixIteration t).status = .Running := (mix_iteration_effect t i indexT accessT).2.2.1.status.trans liveT
  unfold mixIteration at doneS doneT ⊢
  obtain ⟨tail, out⟩ := observed_fragment_public (routine := .mix) mix_rows_replay_bound.2.2.2
    (by decide +kernel) (by decide +kernel) next atControl (rowS.keeps_code codeS) (rowT.keeps_code codeT) doneS doneT
  exact ⟨congrArg₂ List.append head tail, out⟩

set_option maxRecDepth 8192 in
theorem mix_rows_public_trace {base : BitVec 64} {s t : Arm64.State} (count : Nat) (bound : count ≤ 8)
    (same : PublicRegisters mixRowPublicRegisters s t) (pc : s.pc = CtrRoutine.mix.address base + 0x18#64)
    (accessS : MixLoopAccess s) (accessT : MixLoopAccess t) (zeroS : mixRowIndex s = 0#64) (zeroT : mixRowIndex t = 0#64)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) :
    mixRowsEvents s count = mixRowsEvents t count ∧
      PublicRegisters mixRowPublicRegisters (runMixRows s count) (runMixRows t count) := by
  induction count with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    let i : Fin 8 := ⟨n, by omega⟩
    obtain ⟨head, next⟩ := ih (by omega)
    have frontS := run_mix_rows_observed base s accessS zeroS n (by omega) pc liveS codeS
    have frontT := run_mix_rows_observed base t accessT zeroT n (by omega) (same.pc.symm.trans pc) liveT codeT
    obtain ⟨_, indexS, frameS, cursorS⟩ := run_mix_rows_effect s accessS zeroS n (by omega)
    obtain ⟨_, indexT, frameT, _⟩ := run_mix_rows_effect t accessT zeroT n (by omega)
    have atRow : (runMixRows s n).pc = CtrRoutine.mix.address base + 0x18#64 := by
      rw [cursorS, if_neg (by omega : n ≠ 8)]; exact pc
    obtain ⟨tail, out⟩ := mix_iteration_public i next atRow (mix_row_grants frontS accessS i indexS frameS)
      (mix_row_grants frontT accessT i indexT frameT) indexS indexT (frameS.status.trans liveS)
      (frameT.status.trans liveT) (frontS.keeps_code codeS) (frontT.keeps_code codeT)
    exact ⟨congrArg₂ List.append head tail, out⟩

end Crypto.AES128CTR.ARM64
