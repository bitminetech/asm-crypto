import Proofs.BlsG1Mul.ARMStandardReplay

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def counterCode : List Instr := [.moveWide .W64 .MOVZ .x21 255 0]
def counterSet (s : State) := runDecoded counterCode s

theorem counter_checked : checkStraightLine program 132 counterCode = true := by decide +kernel

theorem counter_effect (s : State) :
    (counterSet s).pc = s.pc+4#64 ∧ (counterSet s).sp = s.sp ∧ (counterSet s).status = s.status ∧
    (counterSet s).mem = s.mem ∧ (counterSet s).readReg64 .x21 = 255#64 ∧
    (counterSet s).readReg64 .x19 = s.readReg64 .x19 ∧
    (counterSet s).readReg64 .x20 = s.readReg64 .x20 ∧
    (counterSet s).readReg64 .x22 = s.readReg64 .x22 := by
  simp (config := {decide := true}) [counterSet,counterCode,runDecoded,execInstWithSvc,execMoveWide,
    State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,RegFile.read,RegFile.write]

theorem counter_replay {base : BitVec 64} {s : State} (pc : s.pc = base+132#64)
    (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution base s (decodedEvents counterCode s) (counterSet s) := by
  exact fragment counter_checked pc loaded ((counter_effect s).2.2.1.trans live)

#print axioms counter_effect
#print axioms counter_replay
end Crypto.BlsG1Mul.ARM64.Standard
