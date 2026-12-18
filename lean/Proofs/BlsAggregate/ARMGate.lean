import Proofs.BlsAggregate.ARMCapture

namespace Crypto.BlsAggregate.ARM64
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
open Crypto.ARM64.Imported (runDecoded)
open Arm64
open Crypto.ChaCha20.ARM64 (execute)

theorem gate_bytes : gate = [.cbz .W64 true .x0 72#64] := by decide +kernel

def parseGate : Instr := .cbz .W64 true .x0 72#64

theorem parse_step (s : State) :
    execute parseGate s = s.setPC (s.pc + if s.readReg64 .x0 = 0#64 then 4#64 else 72#64) := by
  by_cases h : s.readReg64 .x0 = 0#64
  · have read : s.readReg .W64 .x0 = 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [parseGate, execute, execInstWithSvc, read, h, State.advancePC, State.setPC]
  · have read : s.readReg .W64 .x0 ≠ 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [parseGate, execute, execInstWithSvc, read, h, State.setPC]

theorem branch (s : State) :
    runDecoded gate s = s.setPC (s.pc + if s.readReg64 .x0 = 0#64 then 4#64 else 72#64) := by
  rw [gate_bytes]
  exact parse_step s

#print axioms gate_bytes
#print axioms parse_step
#print axioms branch

end Crypto.BlsAggregate.ARM64
