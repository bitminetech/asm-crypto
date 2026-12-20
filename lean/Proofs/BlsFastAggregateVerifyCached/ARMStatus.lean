import Proofs.BlsFastAggregateVerifyCached.ARMLocateReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Crypto.BlsFastAggregateVerifyCached.Image
open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)


def statusGate : List Instr := [.ldr .W64 .X64 false .x9 (.Offset .x28 0),.cbz .W64 false .x9 112]

theorem status_checked : checkStraightLine (routineImage arm64Instructions) 292 statusGate = true := by
  decide +kernel

def tag (s : State) := s.mem.read64 (s.readReg64 .x28)
def tagged (s : State) :=
  (s.writeReg64 .x9 (tag s)).setPC (s.pc + if tag s = 0#64 then 116#64 else 8#64)

theorem status_effect (s : State) (read : s.mem.canRead (s.readReg64 .x28) 8 = true) :
    runDecoded statusGate s =
      (s.writeReg64 .x9 (tag s)).setPC (s.pc + if tag s = 0#64 then 116#64 else 8#64) := by
  simp (config := {decide := true}) [State.readReg64, Arm64.RegFile.read] at read
  simp (config := {decide := true}) [statusGate,runDecoded,tag,Arm64.execInstWithSvc,Arm64.execLdr,
    Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,
    State.advancePC,State.setPC,Arm64.Memory.readSized,BitVec.add_assoc,read]
  split <;> rfl


def statusEvents (s : State) := observations s.pc s.sp (tagged s).pc [load (s.readReg64 .x28)]

theorem status_events (s : State) (r : s.mem.canRead (s.readReg64 .x28) 8 = true) :
    decodedEvents statusGate s = statusEvents s := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r
  simp (config := {decide := true}) [statusEvents,statusGate,tagged,tag,observations,load,decodedEvents,
    instructionObservation,dataAccesses,Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.MemWidth.bytes,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,Arm64.RegFile.read,
    Arm64.RegFile.write,State.advancePC,State.setPC,Memory.readSized,BitVec.add_assoc,r]
  all_goals split <;> exact ⟨rfl,rfl⟩

#print axioms status_checked
#print axioms status_effect
#print axioms status_events

end Crypto.BlsFastAggregateVerifyCached.ARM64
