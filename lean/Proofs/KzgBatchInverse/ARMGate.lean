import Proofs.KzgBatchInverse.ARMCapture
import Proofs.ARM64.ImportedArithmetic
namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.ARM64.Imported
open Arm64 (State Instr)
open Crypto.ChaCha20.ARM64 (execute)
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

def emptyGate : Instr := .cbz .W64 false .x22 140#64

theorem gate_bytes :
    gate = [.addSubShift .W64 .SUBS .xzr .x22 .x21 .LSL 0,.bCond .CS 108] ∧
    backGate = [emptyGate] := by decide +kernel

theorem end_effect (s : State) :
    runDecoded gate s =
      (s.setPState (Arm64.AddWithCarry64 (s.readReg64 .x22) (~~~s.readReg64 .x21) true).2).setPC
        (s.pc + if s.readReg64 .x22 < s.readReg64 .x21 then 8#64 else 112#64) := by
  rw [gate_bytes.1]
  simp (config := {decide := true}) [runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubShift,
    Arm64.evalAddSub,Arm64.shiftVal,Arm64.shift64,State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.setPState,Arm64.RegFile.read,Arm64.RegFile.write,
    State.setPC,State.advancePC,Arm64.ConditionHolds,carry64_sub_ge,BitVec.add_assoc,BitVec.lt_def]
  split <;> split <;> first | rfl | omega

theorem empty_step (s : State) :
    execute emptyGate s = s.setPC (s.pc + if s.readReg64 .x22 = 0#64 then 140#64 else 4#64) := by
  by_cases h : s.readReg64 .x22 = 0#64
  · have read : s.readReg .W64 .x22 = 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [emptyGate, execute, Arm64.execInstWithSvc, read, h, State.advancePC, State.setPC]
  · have read : s.readReg .W64 .x22 ≠ 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [emptyGate, execute, Arm64.execInstWithSvc, read, h, State.advancePC, State.setPC]

theorem back_effect (s : State) :
    runDecoded backGate s = s.setPC (s.pc + if s.readReg64 .x22 = 0#64 then 140#64 else 4#64) := by
  rw [gate_bytes.2];exact empty_step s

end Crypto.Kzg.BatchInverse.ARM64
