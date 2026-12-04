import Proofs.KzgCellIndices.ARM64Steps
import Proofs.KzgCellIndices.IndexWord

namespace Crypto.KzgCellIndices.ARM64

open Crypto.ARM64.Imported
open Crypto.Reference.KzgCellIndices

def finish (status : Status) : List Arm64.Instr :=
  returnCode (BitVec.ofNat 16 status.number)

def scanCode : List IndexBytes → List Arm64.Instr
  | [] => finish .ok
  | index :: rest =>
      [readIndex, compareIndex, branchInvalid] ++
        if indexValue index < cellsPerExtendedBlob then
          [decrement, branchRemaining] ++ scanCode rest
        else finish .cellIndex

def invocationCode (indices : List IndexBytes) : List Arm64.Instr :=
  guardEmpty :: scanCode indices

theorem run_append (a b : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (a ++ b) s = runDecoded b (runDecoded a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem scan_bound (indices : List IndexBytes) :
    (scanCode indices).length ≤ 5 * indices.length + 2 := by
  induction indices with
  | nil => decide
  | cons index rest ih =>
      by_cases valid : indexValue index < cellsPerExtendedBlob
      · simp [scanCode, valid]
        omega
      · simp [scanCode, finish, returnCode, valid]
        omega

theorem invocation_bound (indices : List IndexBytes) :
    (invocationCode indices).length ≤ 5 * indices.length + 3 := by
  have bound := scan_bound indices
  simp only [invocationCode, List.length_cons]
  omega

structure Outcome (s out : Arm64.State) (status : Status) : Prop where
  value : out.readReg64 .x0 = BitVec.ofNat 64 status.number
  returnTo : out.pc = s.readReg64 .lr
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  running : out.status = s.status

private theorem finish_state (s : Arm64.State) (status : Status) :
    runDecoded (finish status) s =
      (s.writeReg64 .x0 (BitVec.ofNat 64 status.number)).setPC (s.readReg64 .lr) := by
  cases status <;> simp (config := {decide := true}) [finish, returnCode, Status.number, runDecoded,
    Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg, Arm64.State.readReg,
    Arm64.Reg.x0, Arm64.Reg.lr, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]

theorem finish_outcome (s : Arm64.State) (status : Status) :
    Outcome s (runDecoded (finish status) s) status := by
  rw [finish_state]
  cases status <;> constructor <;> simp (config := {decide := true}) [Status.number, Arm64.Reg.x0,
    Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]

def preserved (s out : Arm64.State) : Prop :=
  out.mem = s.mem ∧ out.readReg64 .lr = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status

private theorem prepend {s next out : Arm64.State} {status : Status}
    (tail : Outcome next out status) (frame : preserved s next) : Outcome s out status :=
  ⟨tail.value, tail.returnTo.trans frame.2.1, tail.memory.trans frame.1,
    tail.stack.trans frame.2.2.1, tail.running.trans frame.2.2.2⟩

theorem read_and_branch (s : Arm64.State) (readable : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    let word := s.mem.read64 (s.readReg64 .x0)
    let out := runDecoded [readIndex, compareIndex, branchInvalid] s
    preserved s out ∧ out.readReg64 .x0 = s.readReg64 .x0 + 8 ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
    out.pc = s.pc + (if word.toNat < 128 then 12 else 28) := by
  have step := load_effect s readable
  let mid := Arm64.execInstWithSvc Arm64.noSyscalls readIndex s
  have rendered : runDecoded [readIndex, compareIndex, branchInvalid] s =
      runDecoded [compareIndex, branchInvalid] mid := rfl
  rw [rendered, compare_effect, show mid = _ from step]
  by_cases valid : (s.mem.read64 (s.regs.regs 0#5)).toNat < 128
  all_goals
    simp (config := {decide := true}) [preserved, Arm64.State.setPC, Arm64.State.setPState,
      Arm64.State.advancePC, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x9, Arm64.Reg.lr,
      Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read,
      BitVec.add_assoc, valid]
  · simp [Nat.not_le.mpr valid]
  · simp [Nat.le_of_not_gt valid]

theorem advance_and_loop (s : Arm64.State) :
    let out := runDecoded [decrement, branchRemaining] s
    preserved s out ∧ out.readReg64 .x0 = s.readReg64 .x0 ∧
      out.readReg64 .x1 = s.readReg64 .x1 - 1#64 := by
  dsimp only
  rw [decrement_effect]
  simp (config := {decide := true}) [preserved, Arm64.State.setPC, Arm64.State.setPState,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.lr, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.write, Arm64.RegFile.read]

theorem scan_outcome (n : Nat) (s : Arm64.State) (bound : n < 2 ^ 64)
    (count : s.readReg64 .x1 = BitVec.ofNat 64 n)
    (readable : ∀ j < n, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true) :
    let indices := inputs s.mem.read64 (s.readReg64 .x0) n
    Outcome s (runDecoded (scanCode indices) s) (check indices) := by
  induction n generalizing s with
  | zero => exact finish_outcome s .ok
  | succ n ih =>
      dsimp only
      rw [inputs_succ]
      let index := encodeIndex (s.mem.read64 (s.readReg64 .x0))
      let indices := inputs s.mem.read64 (s.readReg64 .x0 + 8) n
      let tested := runDecoded [readIndex, compareIndex, branchInvalid] s
      change Outcome s (runDecoded (scanCode (index :: indices)) s) (check (index :: indices))
      have firstRead : s.mem.canRead (s.readReg64 .x0) 8 = true := by
        have atZero := readable 0 (by omega)
        change s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true at atZero
        simpa only [BitVec.add_zero] using atZero
      obtain ⟨testedFrame, pointer, testedCount, _⟩ := read_and_branch s firstRead
      by_cases valid : indexValue index < cellsPerExtendedBlob
      · rw [check_cons_valid indices valid]
        simp only [scanCode, if_pos valid, run_append]
        let next := runDecoded [decrement, branchRemaining] tested
        obtain ⟨nextFrame, nextPointer, nextCount⟩ := advance_and_loop tested
        have frame : preserved s next :=
          ⟨nextFrame.1.trans testedFrame.1, nextFrame.2.1.trans testedFrame.2.1,
            nextFrame.2.2.1.trans testedFrame.2.2.1, nextFrame.2.2.2.trans testedFrame.2.2.2⟩
        have ptr : next.readReg64 .x0 = s.readReg64 .x0 + 8 := nextPointer.trans pointer
        have dec : next.readReg64 .x1 = BitVec.ofNat 64 n := by
          rw [nextCount, testedCount, count]
          exact (count_successor n bound).1
        have restRead : ∀ j < n, next.mem.canRead (next.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true := by
          intro j inside
          rw [frame.1, ptr, BitVec.add_assoc]
          change s.mem.canRead (s.readReg64 .x0 + (8#64 + BitVec.ofNat 64 (8 * j))) 8 = true
          rw [← BitVec.ofNat_add]
          simpa only [Nat.mul_add, Nat.mul_one, Nat.add_comm] using readable (j + 1) (by omega)
        have restInputs : inputs next.mem.read64 (next.readReg64 .x0) n = indices := by
          rw [frame.1, ptr]
        have tail := ih next (by omega) dec restRead
        simp only [restInputs] at tail
        exact prepend tail frame
      · rw [check_cons_invalid indices (Nat.le_of_not_gt valid)]
        simp only [scanCode, if_neg valid, run_append]
        exact prepend (finish_outcome tested .cellIndex) testedFrame

end Crypto.KzgCellIndices.ARM64
