import Proofs.KzgBlobToKzgCommitment.ARMEntry
import Proofs.KzgFrPow.ARMSetup

set_option autoImplicit false

namespace Crypto.Kzg.BlobToKzgCommitment.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation address_delta loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution replay_linked Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.Kzg.FrFromU64.ARM64 (branch_reg)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem saveCode decodedEvents)
open Crypto.Poly1305.ARM64 (run_append call_state fragment_replay checkStraightLine_permitted decodeAt)
open Crypto.X25519.Mul.ARM64 (mov movz)


set_option maxRecDepth 16000
set_option maxHeartbeats 4000000


def headerMem (s : State) : Memory :=
  (s.mem.write64 (s.readReg64 .x23 + 131216#64) 4096#64).write64 (s.readReg64 .x23 + 131224#64) 168232#64

def lincombReady (s : State) : State :=
  let poly := s.readReg64 .x23
  let point := poly + 131072#64
  let a := ((s.writeReg64 .x24 point).writeReg64 .x0 point).writeReg64 .x1 (s.readReg64 .x19)
  let b := ((a.writeReg64 .x2 poly).writeReg64 .x3 4096#64).writeReg64 .x4 (poly + 131216#64)
  let c := ((b.writeReg64 .x10 37160#64).writeReg64 .x10 168232#64).writeReg64 .x9 point
  let d := ((c.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1 poly).writeReg64 .x2 (poly + 131216#64)
  (((d.writeReg64 .x3 (poly + 131224#64)).writeReg64 .x4 point).setMem (headerMem s)).setPC (s.pc + 64#64)

theorem prepare_lincomb_effect (s : State)
    (length : s.mem.canWrite (s.readReg64 .x23 + 131216#64) 8 = true)
    (space : s.mem.canWrite (s.readReg64 .x23 + 131224#64) 8 = true) :
    runDecoded prepareLincomb s = lincombReady s := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read,Reg.x23] at length space
  simp (config := {decide := true}) [prepareLincomb,allocate,headers,arguments,lincombReady,headerMem,
    runDecoded,execute,mov,movz,execInstWithSvc,execLogicalShift,execAddSubShift,
    Crypto.ARM64.Imported.addWithCarry64_add,execAddSubImm,evalAddSub,evalLogical,shiftVal,shift64,
    execMoveWide,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.writeSized,State.setMem,State.writeReg,State.readReg,State.writeReg64,State.readReg64,
    State.advancePC,State.setPC,RegFile.read,RegFile.write,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,
    Reg.x10,Reg.x19,Reg.x23,Reg.x24,Reg.xzr,BitVec.add_assoc,length,space]
  all_goals rfl

def compressReady (s : State) : State :=
  ((s.writeReg64 .x0 (s.readReg64 .x24)).writeReg64 .x1 (s.readReg64 .x22)).setPC (s.pc + 8#64)

theorem prepare_compress_effect (s : State) : runDecoded prepareCompress s = compressReady s := by
  simp (config := {decide := true}) [prepareCompress,compressReady,runDecoded,execInstWithSvc,
    Crypto.ARM64.Imported.addWithCarry64_add,execAddSubImm,evalAddSub,State.writeReg,State.readReg,
    State.writeReg64,State.readReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.BlobToKzgCommitment.ARM64
