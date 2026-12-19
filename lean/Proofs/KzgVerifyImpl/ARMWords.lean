import Proofs.KzgVerifyImpl.ARMSetupReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.VerifyImpl.ARM64

open Crypto.KzgVerifyImpl.Image
open Crypto.Baseline (Address)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def writeOp : List Arm64.Instr := count
def writeOffset : Nat := 664
def writeNext : Nat := 672
def writeDest (s : State) : Address := s.readReg64 .x22
def writtenValue : Address := 2

theorem write_checked :
    checkStraightLine program writeOffset writeOp = true := by
  decide +kernel

def updated (s : State) : State :=
  let t := s.writeReg64 .x9 2#64
  {t with pc := s.pc + (8#64), mem := s.mem.write64 (writeDest s) writtenValue}

theorem write_effect (s : State)
    (write : s.mem.canWrite (writeDest s) 8 = true) :
    runDecoded writeOp s = updated s := by
    simp (config := {decide := true}) [writeDest,State.readReg64,Arm64.RegFile.read] at write
    simp (config := {decide := true}) [updated,writeOp,writeDest,writtenValue,count,
      runDecoded,Arm64.execInstWithSvc,Arm64.execMoveWide,Arm64.execStr,Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.evalAddrMode,Arm64.Memory.writeSized,
      State.setMem,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
      Arm64.RegFile.read,Arm64.RegFile.write,BitVec.add_assoc,write]

#print axioms write_checked
#print axioms write_effect

end Crypto.Kzg.VerifyImpl.ARM64
