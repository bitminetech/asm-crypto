import Proofs.AES128CTR.ARM64CounterBatch
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.Poly1305.ARM64AeadTraceFragments

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine stepEvents nextEvent)

set_option maxRecDepth 8192 in
theorem counter_batch_replay_bound :
    checkStraightLine (routineImage ctrXorInstructions) 0x48 storeCounterCode = true ∧
    checkStraightLine (routineImage ctrXorInstructions) 0x58 [selectCounterMode] = true ∧
    checkStraightLine (routineImage ctrXorInstructions) 0x5c (incrementCode .full ++ [afterFullCounter]) = true ∧
    checkStraightLine (routineImage ctrXorInstructions) 0x68 (incrementCode .low32) = true ∧
    checkStraightLine (routineImage ctrXorInstructions) 0x70 batchControl = true := by
  decide +kernel

attribute [local irreducible] runDecoded runBatchStep

private def counterIncrementEvents (s : Arm64.State) : List InstructionObservation :=
  let selected := runDecoded [selectCounterMode] s
  decodedEvents [selectCounterMode] s ++ decodedEvents
    (if s.readReg64 .x23 = 0#64 then incrementCode .full ++ [afterFullCounter] else incrementCode .low32) selected

private def counterStepEvents (s : Arm64.State) : List InstructionObservation :=
  let staged := runDecoded storeCounterCode s
  (decodedEvents storeCounterCode s ++ counterIncrementEvents staged) ++ decodedEvents batchControl (runBatchIncrement staged)

def counterBatchEvents (s : Arm64.State) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => counterBatchEvents s n ++ counterStepEvents (runBatch s n)

theorem counter_batch_event_bound (s : Arm64.State) (n : Nat) : (counterBatchEvents s n).length ≤ n * 11 := by
  have step (state : Arm64.State) : (counterStepEvents state).length ≤ 11 := by
    simp only [counterStepEvents, counterIncrementEvents, List.length_append, decodedEvents_length]
    split <;> decide +kernel
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [counterBatchEvents, List.length_append, Nat.succ_mul]
    exact Nat.add_le_add ih (step _)

private theorem batch_increment_observed (base : BitVec 64) (s : Arm64.State)
    (pc : s.pc = CtrRoutine.xor.address base + 0x58#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (counterIncrementEvents s) (runBatchIncrement s) := by
  let selected := runDecoded [selectCounterMode] s
  have select := select_counter_mode_effect s
  have active : selected.status = .Running := by
    change (runDecoded [selectCounterMode] s).status = _
    rw [select]
    exact live
  have choose := native_observed_fragment (routine := .xor) counter_batch_replay_bound.2.1 pc loaded active
  have finished : (runBatchIncrement s).status = .Running := (run_batch_increment_effect s).2.2.2.1.trans live
  by_cases mode : s.readReg64 .x23 = 0#64
  · have offset : selected.pc = CtrRoutine.xor.address base + 0x5c#64 := by
      change (runDecoded [selectCounterMode] s).pc = _
      rw [select, if_pos mode]
      change s.pc + 4#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    have path : runBatchIncrement s = runDecoded (incrementCode .full ++ [afterFullCounter]) selected := by
      simp only [runBatchIncrement, ctrMode, mode, if_true, selected]
    rw [path] at finished ⊢
    have next := native_observed_fragment (routine := .xor) counter_batch_replay_bound.2.2.1 offset
      (choose.keeps_code loaded) finished
    simpa only [counterIncrementEvents, if_pos mode] using choose.append next
  · have offset : selected.pc = CtrRoutine.xor.address base + 0x68#64 := by
      change (runDecoded [selectCounterMode] s).pc = _
      rw [select, if_neg mode]
      change s.pc + 16#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    have path : runBatchIncrement s = runDecoded (incrementCode .low32) selected := by
      simp only [runBatchIncrement, ctrMode, mode, if_false, selected]
    rw [path] at finished ⊢
    have next := native_observed_fragment (routine := .xor) counter_batch_replay_bound.2.2.2.1 offset
      (choose.keeps_code loaded) finished
    simpa only [counterIncrementEvents, if_neg mode] using choose.append next

private theorem batch_step_observed (base : BitVec 64) (s : Arm64.State) (i : Fin 4)
    (index : batchIndex s = BitVec.ofNat 64 (16 * i.val))
    (high : s.mem.canWrite (stagingAddress s) 8 = true) (low : s.mem.canWrite (stagingAddress s + 8#64) 8 = true)
    (pc : s.pc = CtrRoutine.xor.address base + 0x48#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (counterStepEvents s) (runBatchStep s) := by
  let staged := runDecoded storeCounterCode s
  let next := runBatchIncrement staged
  obtain ⟨_, _, _, status, storePC⟩ := store_counter_effect s high low
  have active : staged.status = .Running := status.trans live
  have store := native_observed_fragment (routine := .xor) counter_batch_replay_bound.1 pc loaded active
  have atMode : staged.pc = CtrRoutine.xor.address base + 0x58#64 := by
    rw [storePC, pc, BitVec.add_assoc]
    rfl
  have increment := batch_increment_observed base staged atMode active (store.keeps_code loaded)
  have front := store.append increment
  have atControl : next.pc = CtrRoutine.xor.address base + 0x70#64 := by
    rw [(run_batch_increment_effect staged).2.2.2.2.1, atMode, BitVec.add_assoc]
    rfl
  have running : (runBatchStep s).status = .Running := (run_batch_step_effect s i index high low).2.2.2.2.1.trans live
  unfold runBatchStep at running ⊢
  have control := native_observed_fragment (routine := .xor) counter_batch_replay_bound.2.2.2.2 atControl
    (front.keeps_code loaded) running
  exact front.append control

private theorem batch_slot_writes {base : BitVec 64} {s prior : Arm64.State} {events : List InstructionObservation}
    (run : CtrNativeRun base s events prior) (n : Fin 4)
    (index : batchIndex prior = BitVec.ofNat 64 (16 * n.val)) (stack : prior.sp = s.sp)
    (writes : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    prior.mem.canWrite (stagingAddress prior) 8 = true ∧ prior.mem.canWrite (stagingAddress prior + 8#64) 8 = true := by
  have address : stagingAddress prior = s.sp + BitVec.ofNat 64 (16 * n.val) := by
    unfold stagingAddress
    change prior.sp + batchIndex prior = _
    rw [stack, index]
  have fit := n.isLt
  constructor
  · rw [address, run.keeps_write, show 16 * n.val = 8 * (2 * n.val) by omega]
    exact writes ⟨2 * n.val, by omega⟩
  · rw [address, BitVec.add_assoc, ← BitVec.ofNat_add, run.keeps_write, show 16 * n.val + 8 = 8 * (2 * n.val + 1) by omega]
    exact writes ⟨2 * n.val + 1, by omega⟩

theorem counter_batch_observed (base : BitVec 64) (s : Arm64.State) (n : Nat) (limit : n ≤ 4)
    (zero : batchIndex s = 0#64)
    (writes : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (pc : s.pc = CtrRoutine.xor.address base + 0x48#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (counterBatchEvents s n) (runBatch s n) := by
  induction n with
  | zero => exact .nil _ live
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    let prior := runBatch s n
    have front := ih (by omega)
    obtain ⟨_, _, count, stack, status, cursor, _⟩ := run_batch_effect s n (by omega) zero writes
    have location : prior.pc = CtrRoutine.xor.address base + 0x48#64 := by
      rw [cursor, if_neg (by omega : n ≠ 4)]
      exact pc
    obtain ⟨high, low⟩ := batch_slot_writes front i count stack writes
    have next := batch_step_observed base prior i count high low location (status.trans live) (front.keeps_code loaded)
    exact front.append next

theorem counter_batch_replay (base : BitVec 64) (s : Arm64.State) (n : Nat) (limit : n ≤ 4)
    (zero : batchIndex s = 0#64)
    (writes : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (pc : s.pc = CtrRoutine.xor.address base + 0x48#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (runBatch s n) :=
  ⟨counterBatchEvents s n, counter_batch_observed base s n limit zero writes pc live loaded⟩

private theorem store_counter_events (s : Arm64.State)
    (high : s.mem.canWrite (stagingAddress s) 8 = true) (low : s.mem.canWrite (stagingAddress s + 8#64) 8 = true) :
    decodedEvents storeCounterCode s = stepEvents s.pc s.sp
      [[], [], [], [⟨true, stagingAddress s, 8⟩, ⟨true, stagingAddress s + 8#64, 8⟩]] := by
  simp only [stagingAddress, Arm64.Reg.x9, BitVec.add_assoc] at high low
  simp (config := {decide := true}) [storeCounterCode, decodedEvents, stepEvents, nextEvent,
    instructionObservation, dataAccesses, counterRegisters, stagingAddress, Arm64.execInstWithSvc, Arm64.execStp,
    Arm64.execDataProc1, Arm64.execAddSubExt, Arm64.evalAddSub, Arm64.extendVal, addWithCarry64_add,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
    Arm64.Memory.writeSized, Arm64.State.writeReg, Arm64.State.readReg, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x24, Arm64.Reg.x25, high, low, BitVec.add_assoc]

private theorem increment_events_public {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (mode : s.readReg64 .x23 = t.readReg64 .x23) : counterIncrementEvents s = counterIncrementEvents t := by
  have branch (u : Arm64.State) : decodedEvents [selectCounterMode] u =
      [⟨u.pc, u.pc + (if u.readReg64 .x23 = 0#64 then 4#64 else 16#64), u.sp, u.sp, []⟩] := by
    have effect := congrArg Arm64.State.pc (select_counter_mode_effect u)
    have step : (Arm64.execInstWithSvc Arm64.noSyscalls selectCounterMode u).pc =
        u.pc + (if u.readReg64 .x23 = 0#64 then 4#64 else 16#64) := by
      simpa only [runDecoded] using effect
    have stack : (Arm64.execInstWithSvc Arm64.noSyscalls selectCounterMode u).sp = u.sp := by
      have h := congrArg Arm64.State.sp (select_counter_mode_effect u)
      simpa only [runDecoded] using h
    simp only [decodedEvents, instructionObservation, step, stack]
    rfl
  have full (u : Arm64.State) : decodedEvents (incrementCode .full ++ [afterFullCounter]) u =
      [⟨u.pc, u.pc + 4#64, u.sp, u.sp, []⟩,
        ⟨u.pc + 4#64, u.pc + 4#64 + 4#64, u.sp, u.sp, []⟩,
        ⟨u.pc + 4#64 + 4#64, u.pc + 4#64 + 4#64 + 12#64, u.sp, u.sp, []⟩] := rfl
  have low32 (u : Arm64.State) : decodedEvents (incrementCode .low32) u = stepEvents u.pc u.sp [[], []] := rfl
  unfold counterIncrementEvents
  simp only [branch, mode, select_counter_mode_effect]
  split <;> simp only [full, low32, Arm64.State.setPC, pc, sp]

set_option maxRecDepth 8192 in
private theorem counter_step_public {base : BitVec 64} {s t : Arm64.State} (i : Fin 4)
    (same : PublicRegisters [9#5, 23#5] s t) (pc : s.pc = CtrRoutine.xor.address base + 0x48#64)
    (indexS : batchIndex s = BitVec.ofNat 64 (16 * i.val)) (indexT : batchIndex t = BitVec.ofNat 64 (16 * i.val))
    (highS : s.mem.canWrite (stagingAddress s) 8 = true) (lowS : s.mem.canWrite (stagingAddress s + 8#64) 8 = true)
    (highT : t.mem.canWrite (stagingAddress t) 8 = true) (lowT : t.mem.canWrite (stagingAddress t + 8#64) 8 = true)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : counterStepEvents s = counterStepEvents t := by
  let stagedS := runDecoded storeCounterCode s
  let stagedT := runDecoded storeCounterCode t
  obtain ⟨_, _, stackS, statusS, cursorS⟩ := store_counter_effect s highS lowS
  obtain ⟨_, _, stackT, statusT, cursorT⟩ := store_counter_effect t highT lowT
  have idx := same.values 9#5 (by decide)
  have pointer : stagingAddress s = stagingAddress t := by unfold stagingAddress; rw [same.stack, show s.readReg64 .x9 = _ from idx]
  have head : decodedEvents storeCounterCode s = decodedEvents storeCounterCode t := by
    rw [store_counter_events s highS lowS, store_counter_events t highT lowT, same.pc, same.stack, pointer]
  have frameS := decoded_register_frame batchRegisters storeCounterCode s (by decide +kernel)
  have frameT := decoded_register_frame batchRegisters storeCounterCode t (by decide +kernel)
  have publicStagePC := cursorS.trans ((congrArg (· + 16#64) same.pc).trans cursorT.symm)
  have publicStageSP := stackS.trans (same.stack.trans stackT.symm)
  have flag := same.values 23#5 (by decide)
  have publicMode : stagedS.readReg64 .x23 = stagedT.readReg64 .x23 :=
    (frameS.regs 23 (by decide)).trans (flag.trans (frameT.regs 23 (by decide)).symm)
  have increment := increment_events_public publicStagePC publicStageSP publicMode
  have stageS := native_observed_fragment (routine := .xor) counter_batch_replay_bound.1 pc codeS (statusS.trans liveS)
  have stageT := native_observed_fragment (routine := .xor) counter_batch_replay_bound.1 (same.pc.symm.trans pc) codeT (statusT.trans liveT)
  have atModeS : stagedS.pc = CtrRoutine.xor.address base + 0x58#64 := by rw [cursorS, pc, BitVec.add_assoc]; rfl
  have atModeT := publicStagePC.symm.trans atModeS
  have incS := batch_increment_observed base stagedS atModeS stageS.done_running (stageS.keeps_code codeS)
  have incT := batch_increment_observed base stagedT atModeT stageT.done_running (stageT.keeps_code codeT)
  obtain ⟨_, _, nextS, _, pS, preservedS⟩ := run_batch_increment_effect stagedS
  obtain ⟨_, _, nextT, _, pT, preservedT⟩ := run_batch_increment_effect stagedT
  have checkPC : (runBatchIncrement stagedS).pc = CtrRoutine.xor.address base + 0x70#64 := by
    rw [pS, atModeS, BitVec.add_assoc]; rfl
  have check : PublicRegisters [9#5, 23#5] (runBatchIncrement stagedS) (runBatchIncrement stagedT) := by
    refine ⟨pS.trans ((congrArg (· + 24#64) publicStagePC).trans pT.symm), nextS.trans (publicStageSP.trans nextT.symm), ?_⟩
    have savedS := frameS.trans preservedS
    have savedT := frameT.trans preservedT
    intro r actual
    have h : batchRegisters r.toNat = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at actual
      rcases actual with rfl | rfl <;> decide
    exact (savedS.regs r h).trans ((same.values r actual).trans (savedT.regs r h).symm)
  have step (u : Arm64.State) : runBatchStep u = runDecoded batchControl (runBatchIncrement (runDecoded storeCounterCode u)) := by
    unfold runBatchStep
    rfl
  have finishS : (runDecoded batchControl (runBatchIncrement stagedS)).status = .Running := by
    rw [← step]
    exact (run_batch_step_effect s i indexS highS lowS).2.2.2.2.1.trans liveS
  have finishT : (runDecoded batchControl (runBatchIncrement stagedT)).status = .Running := by
    rw [← step]
    exact (run_batch_step_effect t i indexT highT lowT).2.2.2.2.1.trans liveT
  have tail := (observed_fragment_public (routine := .xor) counter_batch_replay_bound.2.2.2.2 (by decide +kernel)
    (by decide +kernel) check checkPC ((stageS.append incS).keeps_code codeS) ((stageT.append incT).keeps_code codeT) finishS finishT).1
  exact congrArg₂ List.append (congrArg₂ List.append head increment) tail

set_option maxRecDepth 8192 in
theorem counter_batch_public_trace {base : BitVec 64} {s t : Arm64.State} (n : Nat) (limit : n ≤ 4)
    (same : PublicRegisters [9#5, 23#5] s t) (pc : s.pc = CtrRoutine.xor.address base + 0x48#64)
    (zeroS : batchIndex s = 0#64) (zeroT : batchIndex t = 0#64)
    (writesS : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writesT : ∀ i : Fin 8, t.mem.canWrite (t.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : counterBatchEvents s n = counterBatchEvents t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    let left := runBatch s n
    let right := runBatch t n
    have head := ih (by omega)
    have frontS := counter_batch_observed base s n (by omega) zeroS writesS pc liveS codeS
    have frontT := counter_batch_observed base t n (by omega) zeroT writesT (same.pc.symm.trans pc) liveT codeT
    obtain ⟨_, _, idxS, stackS, _, cursorS, frameS⟩ := run_batch_effect s n (by omega) zeroS writesS
    obtain ⟨_, _, idxT, stackT, _, cursorT, frameT⟩ := run_batch_effect t n (by omega) zeroT writesT
    have location : left.pc = CtrRoutine.xor.address base + 0x48#64 := by rw [cursorS, if_neg (by omega : n ≠ 4)]; exact pc
    have rightPC : right.pc = left.pc := by simp only [right, left, cursorT, cursorS, if_neg (by omega : n ≠ 4), same.pc]
    have stable : PublicRegisters [9#5, 23#5] left right := by
      refine ⟨rightPC.symm, stackS.trans (same.stack.trans stackT.symm), ?_⟩
      intro r h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact idxS.trans idxT.symm
      · exact (frameS.regs 23 (by decide)).trans ((same.values 23#5 (by decide)).trans (frameT.regs 23 (by decide)).symm)
    obtain ⟨highS, lowS⟩ := batch_slot_writes frontS i idxS stackS writesS
    obtain ⟨highT, lowT⟩ := batch_slot_writes frontT i idxT stackT writesT
    have tail := counter_step_public i stable location idxS idxT highS lowS highT lowT frontS.done_running frontT.done_running
      (frontS.keeps_code codeS) (frontT.keeps_code codeT)
    exact congrArg₂ List.append head tail

end Crypto.AES128CTR.ARM64
