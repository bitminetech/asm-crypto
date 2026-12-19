import Proofs.BlsEthFastAggregateVerify.ARMCode
import Proofs.BlsExpandMessageXmd.ARMEvents

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
namespace Crypto.BlsEthFastAggregateVerify.ARM64

open Crypto.BlsEthFastAggregateVerify.Image

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)


def countOps : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x0 16), .cbz .W64 false .x9 44#64]

theorem count_shape : checkStraightLine (routineImage arm64Instructions) 52 countOps = true := by
  decide +kernel

def itemCount (s : State) := s.mem.read64 (s.readReg64 .x0 + 16#64)
def inspected (s : State) :=
  (s.writeReg64 .x9 (itemCount s)).setPC (s.pc + if itemCount s = 0 then 48#64 else 8#64)

theorem count_effect (s : State) (d : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true) :
    runDecoded countOps s = inspected s := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at d
  simp (config := {decide := true}) [countOps,inspected,itemCount,runDecoded,
    Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Memory.readSized,d,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPC,BitVec.add_assoc]
  split <;> rfl

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

def countLog (s : State) :=
  observations s.pc s.sp (inspected s).pc [load (s.readReg64 .x0 + 16#64)]

theorem count_events (s : State) (d : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true) :
    decodedEvents countOps s = countLog s := by
  rw [countLog,← count_effect s d]
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at d
  simp (config := {decide := true}) [countOps,observations,load,runDecoded,decodedEvents,
    instructionObservation,dataAccesses,Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.MemWidth.bytes,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,
    State.advancePC,State.setPC,d]
  split <;> rfl

#print axioms count_shape
#print axioms count_effect
#print axioms count_events

end Crypto.BlsEthFastAggregateVerify.ARM64
