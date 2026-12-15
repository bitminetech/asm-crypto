import Proofs.BlsAggregateKeys.ARMCapture

namespace Crypto.BlsAggregateKeys.ARM64
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
open Crypto.ARM64.Imported (runDecoded)
open Arm64
open Crypto.ChaCha20.ARM64 (execute)

theorem gate_bytes : gate = [.cbz .W64 true .x0 144#64] := by decide +kernel

def keyGate : Instr := .cbz .W64 true .x0 144#64

theorem key_step (s : State) :
    execute keyGate s = s.setPC (s.pc + if s.readReg64 .x0 = 0#64 then 4#64 else 144#64) := by
  by_cases h : s.readReg64 .x0 = 0#64
  · have read : s.readReg .W64 .x0 = 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [keyGate, execute, execInstWithSvc, read, h, State.advancePC, State.setPC]
  · have read : s.readReg .W64 .x0 ≠ 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [keyGate, execute, execInstWithSvc, read, h, State.advancePC, State.setPC]

theorem branch (s : State) :
    runDecoded gate s = s.setPC (s.pc + if s.readReg64 .x0 = 0#64 then 4#64 else 144#64) := by
  rw [gate_bytes]
  exact key_step s

end Crypto.BlsAggregateKeys.ARM64
