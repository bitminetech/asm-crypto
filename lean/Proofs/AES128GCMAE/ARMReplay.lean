import Proofs.AES128GCMAE.ARMEntry

namespace Crypto.AES128GCMAE.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem read64_eq_of_cells writeWords_canRead writeWords_outside)
open Crypto.Poly1305.ARM64 (Replay callerEnter callerLeave checkStraightLine checkStraightLine_permitted enter_caller
  fragment_replay localInstruction reserveLocals routineImage run_append)

abbrev rejectPrefix := entryPrefix
def capacityPath (underHeader : Bool) : List Arm64.Instr :=
  rejectPrefix ++ if underHeader then [] else countCheck

def rejectPath (underHeader : Bool) : List Arm64.Instr := capacityPath underHeader ++ callerLeave locals

theorem reject_path_bound :
    checkStraightLine (routineImage instructions) 0 rejectPrefix = true ∧
    checkStraightLine (routineImage instructions) 0x48 countCheck = true ∧
    checkStraightLine (routineImage instructions) 0x16c (callerLeave locals) = true := entry_layout

set_option maxRecDepth 8192 in
theorem capacity_replay (base : BitVec 64) (s : Arm64.State) (access : RejectionAccess s)
    (pc : s.pc = base) (live : s.status = .Running)
    (loaded : ((routineImage instructions) base).CodeLoaded s.mem) :
    ∃ seen : List InstructionObservation,
      Replay ((routineImage instructions) base) s
        (capacityPath (decide ((entryCapacity s).toNat < 40))) seen (capacityBranch s) := by
  let entered := reserveLocals (enteredState s 96#64) locals
  let arguments := runDecoded entryArguments entered
  let first := runDecoded capacityCheck arguments
  have start : runDecoded (callerEnter locals) s = entered :=
    enter_caller s locals access.aligned access.frameAligned access.frameWrite
  have frame : entered.mem = frameMem s 96#64 := rfl
  have source : entered.readReg64 .x2 = s.readReg64 .x2 := rfl
  have target : entered.readReg64 .x4 = s.readReg64 .x4 := rfl
  have sourceRead : entered.mem.canRead (entered.readReg64 .x2 + 16#64) 8 = true := by
    rw [frame, source]
    exact writeWords_canRead _ _ _ _ _ _ access.inputRead
  have targetRead : entered.mem.canRead (entered.readReg64 .x4) 8 = true := by
    rw [frame, target]
    exact writeWords_canRead _ _ _ _ _ _ access.outputRead
  have cap : entryCapacity entered = entryCapacity s := by
    unfold entryCapacity
    rw [frame, target]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (access.outputOutsideFrame j))
  obtain ⟨_, _, _, _, _, _, capacity, _, _, _, argPC, argLive⟩ := entry_arguments_effect entered sourceRead targetRead
  obtain ⟨firstPC, _, _, firstLive, _, _, _⟩ := capacity_result arguments
  have enteredPC : entered.pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = _
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have firstAt : first.pc = (if (entryCapacity s).toNat < 40 then base + 0x16c#64 else base + 0x48#64) := by
    change first.pc = _
    change arguments.readReg64 .x9 = _ at capacity
    rw [firstPC, capacity, cap, argPC, enteredPC, pc]
    by_cases under : (entryCapacity s).toNat < 40 <;> simp [under, BitVec.add_assoc]
  have prefixRun : runDecoded rejectPrefix s = first := by
    unfold rejectPrefix entryPrefix first arguments
    simp only [run_append, start]
  have prefixLive : first.status = .Running := firstLive.trans (argLive.trans live)
  obtain ⟨front, ranFront⟩ := fragment_replay reject_path_bound.1 (by simpa using pc) loaded
    (by rw [prefixRun]; exact prefixLive)
  rw [prefixRun] at ranFront
  have afterPrefix := ranFront.keeps_code (checkStraightLine_permitted reject_path_bound.1) loaded
  have enterGuard : capacityBranch s = runGuard arguments := by unfold capacityBranch arguments; rw [start]
  by_cases under : (entryCapacity s).toNat < 40
  · have direct : capacityBranch s = first := by
      rw [enterGuard, runGuard]
      change (if first.pc = arguments.pc + 8#64 then _ else _) = first
      have different : base + 0x16c#64 ≠ base + 0x48#64 := by
        intro eq
        exact (by decide : 0x16c#64 ≠ 0x48#64) ((BitVec.add_right_inj base).mp eq)
      have ready : arguments.pc + 8#64 = base + 0x48#64 := by
        rw [argPC, enteredPC, pc]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [firstAt, if_pos under, ready, if_neg different]
    rw [direct]
    exact ⟨front, by simpa only [capacityPath, decide_eq_true under, if_true, List.append_nil] using ranFront⟩
  · have next : first.pc = base + 0x48#64 := by rw [firstAt, if_neg under]
    have ready : arguments.pc + 8#64 = base + 0x48#64 := by
      rw [argPC, enteredPC, pc]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have second : capacityBranch s = runDecoded countCheck first := by
      rw [enterGuard, runGuard]
      change (if first.pc = arguments.pc + 8#64 then _ else _) = _
      rw [next, ready, if_pos rfl]
    have countLive : (runDecoded countCheck first).status = .Running := by
      rw [← second, enterGuard]
      exact (guard_effect arguments).2.2.2.1.trans (argLive.trans live)
    obtain ⟨middle, ranMiddle⟩ := fragment_replay reject_path_bound.2.1 next afterPrefix countLive
    rw [← second] at ranMiddle
    exact ⟨front ++ middle, by simpa only [capacityPath, decide_eq_false under, if_false] using ranFront.append ranMiddle⟩

theorem capacity_path_permitted (underHeader : Bool) :
    (capacityPath underHeader).all localInstruction = true := by
  cases underHeader <;> decide +kernel

set_option maxRecDepth 8192 in
theorem rejection_replay (base : BitVec 64) (s : Arm64.State) (access : RejectionAccess s)
    (short : (entryCapacity s).toNat < 40 + (entryCount s).toNat)
    (pc : s.pc = base) (live : s.status = .Running)
    (loaded : ((routineImage instructions) base).CodeLoaded s.mem) :
    ∃ seen : List InstructionObservation,
      Replay ((routineImage instructions) base) s (rejectPath (decide ((entryCapacity s).toNat < 40))) seen (rejectExecution s) := by
  obtain ⟨front, guard⟩ := capacity_replay base s access pc live loaded
  have afterGuard := guard.keeps_code (capacity_path_permitted _) loaded
  have branch := (reject_execution_effect s access short).1
  have endLive := (reject_execution_effect s access short).2.2.2.2.1.trans live
  have returnAt : (capacityBranch s).pc = base + 0x16c#64 := branch.trans (congrArg (· + 0x16c#64) pc)
  obtain ⟨back, finish⟩ := fragment_replay reject_path_bound.2.2 returnAt afterGuard endLive
  exact ⟨front ++ back, guard.append finish⟩

theorem rejection_instruction_count (base : BitVec 64) (s : Arm64.State) (access : RejectionAccess s)
    (short : (entryCapacity s).toNat < 40 + (entryCount s).toNat)
    (pc : s.pc = base) (live : s.status = .Running)
    (loaded : ((routineImage instructions) base).CodeLoaded s.mem) :
    let underHeader := decide ((entryCapacity s).toNat < 40)
    ∃ seen : List InstructionObservation,
      Replay ((routineImage instructions) base) s (rejectPath underHeader) seen (rejectExecution s) ∧
      seen.length = if underHeader then 26 else 28 := by
  obtain ⟨events, run⟩ := rejection_replay base s access short pc live loaded
  have length (under : Bool) : (rejectPath under).length = if under then 26 else 28 := by
    cases under <;> decide +kernel
  exact ⟨events, run, run.event_count.trans (length _)⟩

end Crypto.AES128GCMAE.ARM64
