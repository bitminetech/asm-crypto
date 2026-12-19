import Proofs.BlsCoreVerifyPoint.ARMSubgroup

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.ARM64.Wrapper

open Crypto.BlsCoreVerifyPoint.Image
open Crypto.Baseline (Address)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.BlsFp2Sqrt.ARM64 (compare_branch_state)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def writeOp (header : Bool) : List Arm64.Instr := if header then pairArgs.take 2 else clear
def writeOffset (header : Bool) : Nat := if header then 304 else 52
def writeNext (header : Bool) : Nat := if header then 312 else 56
def writeDest (header : Bool) (s : State) : Address := if header then s.readReg64 .x22 else s.readReg64 .x23
def writtenValue (header : Bool) : Address := if header then 2 else 0

theorem write_checked (header : Bool) :
    checkStraightLine program (writeOffset header) (writeOp header) = true := by
  cases header <;> decide +kernel

def updated (header : Bool) (s : State) : State :=
  let t := if header then s.writeReg64 .x9 2#64 else s
  {t with pc := s.pc + (if header then 8#64 else 4#64), mem := s.mem.write64 (writeDest header s) (writtenValue header)}

theorem write_effect (header : Bool) (s : State)
    (write : s.mem.canWrite (writeDest header s) 8 = true) :
    runDecoded (writeOp header) s = updated header s := by
  cases header <;>
    simp (config := {decide := true}) [writeDest,State.readReg64,Arm64.RegFile.read] at write <;>
    simp (config := {decide := true}) [updated,writeOp,writeDest,writtenValue,clear,pairArgs,
      runDecoded,Arm64.execInstWithSvc,Arm64.execMoveWide,Arm64.execStr,Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.evalAddrMode,Arm64.Memory.writeSized,
      State.setMem,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
      Arm64.RegFile.read,Arm64.RegFile.write,BitVec.add_assoc,write]

#print axioms write_checked
#print axioms write_effect

end Crypto.BlsCoreVerifyPoint.ARM64.Wrapper
