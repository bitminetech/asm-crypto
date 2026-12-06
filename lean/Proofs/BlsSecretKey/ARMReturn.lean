import Proofs.BlsSecretKey.ARMDecision
import Proofs.ModularAdd.ARMMemory

namespace Crypto.BlsSecretKey.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd (Word)
open Crypto.P256.ModAdd.ARM64 (WriteBlock writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

def acceptedResult (s : State) : State :=
  let memory := writeLimbs s.mem (s.readReg64 .x1) (inputRegs s)
  ((s.setMem memory).writeReg64 .x0 0#64).setPC (s.readReg64 .lr)

def rejectedResult (s : State) : State :=
  (s.writeReg64 .x0 4#64).setPC (s.readReg64 .lr)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4700000 in
theorem return_valid (s : State) (writable : WriteBlock s.mem (s.readReg64 .x1)) :
    runDecoded success s = acceptedResult s := by
  have h0 : s.mem.canWrite (s.regs.regs 1#5) 8 = true := writable.first
  have h1 : s.mem.canWrite (s.regs.regs 1#5 + 8#64) 8 = true := writable.second
  have h2 : s.mem.canWrite (s.regs.regs 1#5 + 16#64) 8 = true := writable.third
  have h3 : s.mem.canWrite (s.regs.regs 1#5 + 24#64) 8 = true := writable.fourth
  simp (config := {decide := true}) [success, acceptedResult, inputRegs, runDecoded, execInstWithSvc, execStp,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.writeSized,
    execMoveWide, State.writeReg, State.readReg, State.writeReg64, State.readReg64,
    State.setMem, State.setPC, State.advancePC, RegFile.read, RegFile.write, writeLimbs, wordAt,
    writeWords, BitVec.add_assoc, h0, h1, h2, h3]

theorem return_invalid (s : State) : runDecoded failure s = rejectedResult s := by
  simp (config := {decide := true}) [failure, rejectedResult, runDecoded, execInstWithSvc, execMoveWide,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setPC, State.advancePC,
    RegFile.read, RegFile.write]

end Crypto.BlsSecretKey.ARM64
