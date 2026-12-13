import Proofs.KzgCellIndices.ARM64Entry
import Proofs.ARM64.ImportedHeaderRelation

namespace Crypto.KzgCellIndices.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Address)
open Crypto.Reference.KzgCellIndices
open Crypto.Poly1305.ARM64 (Replay)

def observations : List Arm64.Instr → Arm64.State → List InstructionObservation
  | [], _ => []
  | i :: rest, s => instructionObservation i s :: observations rest (execute i s)

theorem observations_append (a b : List Arm64.Instr) (s : Arm64.State) :
    observations (a ++ b) s = observations a s ++ observations b (runDecoded a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [observations, List.cons_append, runDecoded, ih]

theorem replay_observations {image : Arm64.Program} {s out : Arm64.State}
    {code : List Arm64.Instr} {events : List InstructionObservation}
    (replay : Replay image s code events out) : events = observations code s := by
  induction replay with
  | nil => rfl
  | step _ _ _ _ ih => simp only [observations, ih, Crypto.ChaCha20.ARM64.execute]

def observation (pc next sp : Address) (reads : List DataAccess := []) : InstructionObservation :=
  ⟨pc, next, sp, sp, reads⟩

def finishTrace (pc sp link : Address) : List InstructionObservation :=
  [observation pc (pc + 4) sp, observation (pc + 4) link sp]

def compareTrace (pc sp ptr : Address) (valid : Bool) : List InstructionObservation :=
  [observation pc (pc + 4) sp [⟨false, ptr, 8⟩],
   observation (pc + 4) (pc + 8) sp,
   observation (pc + 8) (pc + if valid then 12 else 28) sp]

def latchTrace (pc sp : Address) (last : Bool) : List InstructionObservation :=
  [observation pc (pc + 4) sp,
   observation (pc + 4) (pc + if last then 8 else -12) sp]

def scanTrace (pc sp ptr link : Address) : List IndexBytes → List InstructionObservation
  | [] => finishTrace pc sp link
  | index :: rest =>
      let valid := decide (indexValue index < cellsPerExtendedBlob)
      compareTrace pc sp ptr valid ++
        if valid then
          latchTrace (pc + 12) sp rest.isEmpty ++
            scanTrace (pc + if rest.isEmpty then 20 else 0) sp (ptr + 8) link rest
        else finishTrace (pc + 28) sp link

private theorem finish_observes (s : Arm64.State) (status : Status) :
    observations (finish status) s = finishTrace s.pc s.sp (s.readReg64 .lr) := by
  cases status <;>
    simp (config := {decide := true}) [observations, finish, returnCode, Status.number, finishTrace,
      observation, instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execMoveWide,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.Reg.x0,
      Arm64.Reg.lr, Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem compare_observes (s : Arm64.State) (readable : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    observations [readIndex, compareIndex, branchInvalid] s =
      compareTrace s.pc s.sp (s.readReg64 .x0) (decide ((s.mem.read64 (s.readReg64 .x0)).toNat < 128)) := by
  let ready := execute readIndex s
  let after := runDecoded [readIndex, compareIndex, branchInvalid] s
  have shape := load_effect s readable
  have frame := read_and_branch s readable
  have third : (execute branchInvalid (execute compareIndex ready)).pc = after.pc := rfl
  have thirdSP : (execute branchInvalid (execute compareIndex ready)).sp = after.sp := rfl
  change instructionObservation readIndex s :: instructionObservation compareIndex ready ::
    [instructionObservation branchInvalid (execute compareIndex ready)] = _
  have afterSP : after.sp = s.sp := frame.1.2.2.1
  have afterPC : after.pc = s.pc + if (s.mem.read64 (s.readReg64 .x0)).toNat < 128 then 12 else 28 :=
    frame.2.2.2
  simp only [instructionObservation, third, thirdSP, afterSP, afterPC]
  rw [show ready = _ from shape]
  have allowed : s.mem.canRead (s.regs.regs 0#5) 8 = true := readable
  by_cases valid : (s.mem.read64 (s.regs.regs 0#5)).toNat < 128 <;>
    simp [compareTrace, observation, dataAccesses, readIndex, compareIndex, branchInvalid,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.writeReg,
      Arm64.evalAddrMode, Arm64.AddrMode.baseReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.MemWidth.bytes, Arm64.State.advancePC, Arm64.State.setPC, allowed,
      Arm64.State.setPState, Arm64.Reg.x0, Arm64.Reg.x9, Arm64.State.writeReg64,
      Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read, valid, BitVec.add_assoc]

private theorem latch_observes (s : Arm64.State) :
    observations [decrement, branchRemaining] s =
      latchTrace s.pc s.sp (decide (s.readReg64 .x1 - 1#64 = 0#64)) := by
  let mid := execute decrement s
  have endSP : (execute branchRemaining mid).sp = s.sp := (advance_and_loop s).1.2.2.1
  have endPC : (execute branchRemaining mid).pc =
      s.pc + (if s.readReg64 .x1 - 1#64 = 0#64 then 8 else -12) := by
    change (runDecoded [decrement, branchRemaining] s).pc = _
    rw [decrement_effect]
    rfl
  change instructionObservation decrement s :: [instructionObservation branchRemaining mid] = _
  simp only [instructionObservation, endSP, endPC]
  by_cases last : s.readReg64 .x1 - 1#64 = 0#64 <;>
    simp [mid, latchTrace, observation, dataAccesses, decrement, branchRemaining, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.setPState,
      Arm64.State.advancePC, Arm64.Reg.x1, Arm64.State.writeReg64, last]

theorem scan_observes (n : Nat) (s : Arm64.State) (fits : n < 2 ^ 64)
    (count : s.readReg64 .x1 = BitVec.ofNat 64 n)
    (reads : ∀ j < n, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true) :
    let indices := inputs s.mem.read64 (s.readReg64 .x0) n
    observations (scanCode indices) s = scanTrace s.pc s.sp (s.readReg64 .x0) (s.readReg64 .lr) indices := by
  induction n generalizing s with
  | zero => exact finish_observes s .ok
  | succ n ih =>
      dsimp only
      rw [inputs_succ]
      let index := encodeIndex (s.mem.read64 (s.readReg64 .x0))
      let indices := inputs s.mem.read64 (s.readReg64 .x0 + 8) n
      let checked := runDecoded [readIndex, compareIndex, branchInvalid] s
      change observations (scanCode (index :: indices)) s =
        scanTrace s.pc s.sp (s.readReg64 .x0) (s.readReg64 .lr) (index :: indices)
      have firstRead : s.mem.canRead (s.readReg64 .x0) 8 = true := by
        have atZero := reads 0 (by omega)
        change s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true at atZero
        simpa only [BitVec.add_zero] using atZero
      obtain ⟨frame, pointer, remaining, pc⟩ := read_and_branch s firstRead
      by_cases valid : indexValue index < cellsPerExtendedBlob
      · have word : (s.mem.read64 (s.readReg64 .x0)).toNat < 128 := by
          simpa only [index, indexValue_encode, cellsPerExtendedBlob] using valid
        have model : decide (indexValue index < cellsPerExtendedBlob) = true := decide_eq_true valid
        simp only [scanCode, scanTrace, if_pos valid, observations_append, compare_observes s firstRead,
          word, model, decide_true, if_true]
        let next := runDecoded [decrement, branchRemaining] checked
        obtain ⟨nextFrame, nextPointer, nextCounter⟩ := advance_and_loop checked
        have memory : next.mem = s.mem := nextFrame.1.trans frame.1
        have nextPtr : next.readReg64 .x0 = s.readReg64 .x0 + 8 := nextPointer.trans pointer
        have dec : checked.readReg64 .x1 - 1#64 = BitVec.ofNat 64 n := by
          rw [remaining, count]
          exact (count_successor n fits).1
        have empty : indices.isEmpty = decide (n = 0) := by
          exact inputs_isEmpty _ _ _
        have last : decide (checked.readReg64 .x1 - 1#64 = 0#64) = indices.isEmpty := by
          rw [dec, empty]
          by_cases zero : n = 0
          · subst n; rfl
          · have nz : BitVec.ofNat 64 n ≠ 0#64 := mt (count_successor n fits).2.2.mp zero
            simp [zero, nz]
        have here : checked.pc = s.pc + 12#64 := by rw [pc, if_pos word]; rfl
        have nextPC : next.pc = s.pc + (if indices.isEmpty then 20 else 0) := by
          dsimp only [next]
          rw [decrement_effect]
          change checked.pc + (if checked.readReg64 .x1 - 1#64 = 0#64 then 8 else -12) = _
          rw [here, dec, empty]
          by_cases zero : n = 0
          · simp [zero, BitVec.add_assoc]
          · have nz : BitVec.ofNat 64 n ≠ 0#64 := mt (count_successor n fits).2.2.mp zero
            simp [zero, nz, BitVec.add_assoc]
        have nextReads : ∀ j < n, next.mem.canRead (next.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true := by
          intro j fit
          rw [memory, nextPtr, BitVec.add_assoc]
          change s.mem.canRead (s.readReg64 .x0 + (8#64 + BitVec.ofNat 64 (8 * j))) 8 = true
          rw [← BitVec.ofNat_add]
          simpa only [Nat.mul_add, Nat.mul_one, Nat.add_comm] using reads (j + 1) (by omega)
        have inputsSame : inputs next.mem.read64 (next.readReg64 .x0) n = indices := by rw [memory, nextPtr]
        have tail := ih next (by omega) (nextCounter.trans dec) nextReads
        simp only [inputsSame] at tail
        rw [latch_observes, last, tail, nextPC, nextPtr,
          nextFrame.2.1, frame.2.1, nextFrame.2.2.1, frame.2.2.1, here]
        rfl
      · have word : ¬(s.mem.read64 (s.readReg64 .x0)).toNat < 128 := by
          simpa only [index, indexValue_encode, cellsPerExtendedBlob] using valid
        have model : decide (indexValue index < cellsPerExtendedBlob) = false := decide_eq_false valid
        simp only [scanCode, scanTrace, if_neg valid, observations_append, compare_observes s firstRead,
          word, model, decide_false, Bool.false_eq_true, if_false, finish_observes, pc, if_neg word,
          frame.2.1, frame.2.2.1]

def invocationTrace (pc sp ptr link : Address) (indices : List IndexBytes) : List InstructionObservation :=
  let next := pc + if indices.isEmpty then 24 else 4
  observation pc next sp :: scanTrace next sp ptr link indices

theorem invocation_observes (n : Nat) (s : Arm64.State) (fits : n < 2 ^ 64)
    (count : s.readReg64 .x1 = BitVec.ofNat 64 n)
    (reads : ∀ j < n, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true) :
    let indices := inputs s.mem.read64 (s.readReg64 .x0) n
    observations (invocationCode indices) s = invocationTrace s.pc s.sp (s.readReg64 .x0) (s.readReg64 .lr) indices := by
  dsimp only
  let after := execute guardEmpty s
  let indices := inputs s.mem.read64 (s.readReg64 .x0) n
  have shape : after = _ := guard_effect s
  have reg (r : Arm64.Reg) : after.readReg64 r = s.readReg64 r := by
    rw [shape]
    cases s; cases r <;> rfl
  have memory : after.mem = s.mem := by rw [shape]; rfl
  have stack : after.sp = s.sp := by rw [shape]; rfl
  have emptyData : indices.isEmpty = decide (n = 0) := inputs_isEmpty _ _ _
  have next : after.pc = s.pc + (if indices.isEmpty then 24 else 4) := by
    rw [shape]
    change s.pc + (if s.readReg64 .x1 = 0#64 then 24 else 4) = _
    rw [count, emptyData]
    by_cases empty : n = 0
    · subst n; rfl
    · have nz : BitVec.ofNat 64 n ≠ 0#64 := by
        intro zero
        have small := congrArg BitVec.toNat zero
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, BitVec.toNat_zero] at small
        exact empty small
      simp [empty, nz]
  have afterReads : ∀ j < n, after.mem.canRead (after.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true := by
    simpa only [memory, reg] using reads
  have tail := scan_observes n after fits ((reg _).trans count) afterReads
  change instructionObservation guardEmpty s :: observations (scanCode indices) after = _
  have sameInputs : inputs after.mem.read64 (after.readReg64 .x0) n = indices := by rw [memory, reg]
  simp only [sameInputs] at tail
  rw [tail, next, stack, reg, reg]
  change (⟨s.pc, after.pc, s.sp, after.sp, dataAccesses guardEmpty s⟩ : InstructionObservation) :: _ = _
  rw [next, stack]
  rfl


theorem pointer_observes (s : Arm64.State)
    (readCount : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (reads : ∀ j < (loadedCount s).toNat,
      s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true) :
    let indices := inputs s.mem.read64 (s.readReg64 .x0) (loadedCount s).toNat
    observations (pointerCode indices) s =
      observation s.pc (s.pc + 4) s.sp [⟨false, s.readReg64 .x1, 8⟩] ::
        invocationTrace (s.pc + 4) s.sp (s.readReg64 .x0) (s.readReg64 .lr) indices := by
  let mid := execute loadCount s
  have shape : mid = _ := count_effect s readCount
  have midMem : mid.mem = s.mem := by rw [shape]; rfl
  have midPtr : mid.readReg64 .x0 = s.readReg64 .x0 := by
    rw [shape]
    simp (config := {decide := true}) [Arm64.State.advancePC, Arm64.Reg.x0,
      Arm64.Reg.x1, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
  have midLink : mid.readReg64 .lr = s.readReg64 .lr := by
    rw [shape]
    simp (config := {decide := true}) [Arm64.State.advancePC, Arm64.Reg.lr,
      Arm64.Reg.x1, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
  have midCount : mid.readReg64 .x1 = BitVec.ofNat 64 (loadedCount s).toNat := by
    rw [shape]
    simp [Arm64.State.advancePC, loadedCount, Arm64.Reg.x1, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
  have midReads : ∀ j < (loadedCount s).toNat,
      mid.mem.canRead (mid.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true := by
    simpa only [midMem, midPtr] using reads
  have tail := invocation_observes _ mid (loadedCount s).isLt midCount midReads
  have first : instructionObservation loadCount s =
      observation s.pc (s.pc + 4) s.sp [⟨false, s.readReg64 .x1, 8⟩] := by
    change InstructionObservation.mk s.pc mid.pc s.sp mid.sp (dataAccesses loadCount s) = _
    rw [shape]
    simp [observation, dataAccesses, loadCount, Arm64.evalAddrMode,
      Arm64.MemWidth.bytes, Arm64.State.advancePC]
  have midPC : mid.pc = s.pc + 4 := by rw [shape]; rfl
  have midSP : mid.sp = s.sp := by rw [shape]; rfl
  simp only [midMem, midPtr, midLink, midPC, midSP] at tail
  change instructionObservation loadCount s :: observations (invocationCode _) mid = _
  rw [first, tail]

end Crypto.KzgCellIndices.ARM64
