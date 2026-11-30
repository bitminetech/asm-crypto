import Proofs.ChaCha20.ARM64Round
import Proofs.ChaCha20.Stream
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported

def controlCode : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .x16 .x16 1#12 false,
   .bCond .NE 0xfffffffffffffe7c#64]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem control_decoded :
    ((blockInstructions.drop (loopControl / 4)).take 2).mapM decodeChunk =
      some controlCode := by decide +kernel

@[simp] private theorem readWords_controlWrite (cpu : Arm64.State) (value : BitVec 64) :
    readWords (cpu.writeReg64 .x16 value) = readWords cpu := by
  apply Vector.ext
  intro i within
  have n16 : BitVec.ofNat 5 i ≠ 16#5 := by
    intro same
    have h := congrArg BitVec.toNat same
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at h
    change i = 16 at h
    omega
  have n31 : BitVec.ofNat 5 i ≠ 31#5 := by
    intro same
    have h := congrArg BitVec.toNat same
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at h
    change i = 31 at h
    omega
  simp [readWords, slotReg, Arm64.State.readReg32, Arm64.Reg.x16, n16, n31]

@[simp] private theorem readWords_controlPC (cpu : Arm64.State) (pc : BitVec 64) :
    readWords (cpu.setPC pc) = readWords cpu := by
  apply Vector.ext
  intro i within
  simp [readWords, Arm64.State.readReg32]

@[simp] private theorem readWords_controlFlags (cpu : Arm64.State) (flags : Arm64.PState) :
    readWords (cpu.setPState flags) = readWords cpu := by
  apply Vector.ext
  intro i within
  simp [readWords, Arm64.State.readReg32]

private theorem control_flags : ∀ i : Fin 10,
    let t := BitVec.ofNat 64 (i.val + 1)
    (Arm64.AddWithCarry64 t 0xfffffffffffffffe#64 true).1 = BitVec.ofNat 64 i.val ∧
    (Arm64.AddWithCarry64 t 0xfffffffffffffffe#64 true).2.z = (i.val == 0) := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem control_effect (cpu : Arm64.State) (i : Fin 10)
    (counter : cpu.readReg64 .x16 = BitVec.ofNat 64 (i.val + 1)) :
    let out := runDecoded controlCode cpu
    out.pc = cpu.pc + (if i.val = 0 then 8#64 else -384#64) ∧
    out.readReg64 .x16 = BitVec.ofNat 64 i.val ∧ readWords out = readWords cpu ∧
    controlStable out = controlStable cpu ∧ nonvolatile out = nonvolatile cpu := by
  have flags := control_flags i
  dsimp only at flags
  have executeControl :
      let f := (Arm64.AddWithCarry64 (BitVec.ofNat 64 (i.val + 1)) 0xfffffffffffffffe#64 true).2
      runDecoded controlCode cpu = (((cpu.writeReg64 .x16 (BitVec.ofNat 64 i.val)).setPState f)).setPC
        (cpu.pc + (if i.val = 0 then 8#64 else -384#64)) := by
    by_cases done : i.val = 0 <;>
      simp [controlCode, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
        Arm64.State.readReg, Arm64.State.writeReg, Arm64.evalAddSub, counter, flags.1, flags.2,
        Arm64.ConditionHolds, Arm64.State.setPC, Arm64.State.advancePC, done, BitVec.add_assoc]
    all_goals cases cpu <;> rfl
  rw [executeControl]
  simp [Arm64.Reg.x16, nv_write_gpr, readWords_controlWrite]
  all_goals first | rfl | decide

def loopRoundCode : List Arm64.Instr := doubleCode.map armInstruction ++ controlCode

def runLoop : Nat → Arm64.State → Arm64.State
  | 0, cpu => cpu
  | n + 1, cpu => runLoop n (runDecoded loopRoundCode cpu)

private theorem run_append (a b : List Arm64.Instr) (cpu : Arm64.State) :
    runDecoded (a ++ b) cpu = runDecoded b (runDecoded a cpu) := by
  induction a generalizing cpu with
  | nil => rfl
  | cons instruction rest ih => exact ih (execute instruction cpu)

private theorem stable_to_controlStable {a b : Arm64.State} (same : stable a = stable b) :
    controlStable a = controlStable b :=
  congrArg (fun s : Arm64.State => { s with pstate := Arm64.PState.zero }) same

set_option maxHeartbeats 5000000 in
theorem loop_effect (n : Nat) (bounded : n ≤ 10) (cpu : Arm64.State)
    (timer : cpu.readReg64 .x16 = BitVec.ofNat 64 n) :
    let out := runLoop n cpu
    readWords out = rounds n (readWords cpu) ∧
    out.pc = cpu.pc + (if n = 0 then 0#64 else 392#64) ∧
    out.readReg64 .x16 = 0#64 ∧ controlStable out = controlStable cpu ∧
    nonvolatile out = nonvolatile cpu := by
  induction n generalizing cpu with
  | zero => simp [runLoop, rounds, timer]
  | succ n ih =>
    let body := runDecoded (doubleCode.map armInstruction) cpu
    let next := runDecoded controlCode body
    have step := execute_round_operations doubleCode cpu
    change readWords body = _ ∧ stable body = _ ∧ nonvolatile body = _ ∧
      body.readReg64 .x16 = _ ∧ body.pc = _ at step
    let i : Fin 10 := ⟨n, by omega⟩
    have after := control_effect body i (step.2.2.2.1.trans timer)
    change next.pc = _ ∧ next.readReg64 .x16 = _ ∧ readWords next = _ ∧
      controlStable next = _ ∧ nonvolatile next = _ at after
    have tail := ih (by omega) next after.2.1
    rw [runLoop, loopRoundCode, run_append]
    change readWords (runLoop n next) = _ ∧ _
    refine ⟨?_, ?_, tail.2.2.1,
      (tail.2.2.2.1.trans after.2.2.2.1).trans (stable_to_controlStable step.2.1),
      (tail.2.2.2.2.trans after.2.2.2.2).trans step.2.2.1⟩
    · rw [tail.1, after.2.2.1, step.1, double_code, rounds]
    · rw [tail.2.1, after.1, step.2.2.2.2]
      have roundLength : BitVec.ofNat 64 (4 * doubleCode.length) = 384#64 := by decide +kernel
      by_cases empty : n = 0 <;>
        simp [i, empty, roundLength, BitVec.add_assoc]

end Crypto.ChaCha20.ARM64
