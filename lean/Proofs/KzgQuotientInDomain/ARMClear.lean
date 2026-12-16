import Proofs.KzgQuotientInDomain.ARMOperations
import Proofs.KzgBatchInverse.ARMStep

namespace Crypto.Kzg.QuotientInDomain.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.HMACSHA256.ARM64 (writeWords)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem start_effect (s : State) :
    runDecoded start s = (s.writeReg64 .x26 0).setPC (s.pc + 4#64) := by
  rw [start_bytes]
  simp (config := {decide := true}) [startOps,runDecoded,execInstWithSvc,execMoveWide,
    State.writeReg,State.writeReg64,State.advancePC,State.setPC]

def cleared (s : State) :=
  let dst := s.readReg64 .x19
  let t := ((s.writeReg64 .x12 dst).writeReg64 .x12 (dst+16#64)).writeReg64 .x12 (dst+32#64)
  ((t.setMem (writeWords s.mem dst (fun _ => 0) 4)).writeReg64 .x26 0).setPC (s.pc + 16#64)

theorem clear_effect (s : State) (w : WriteBlock s.mem (s.readReg64 .x19)) :
    runDecoded clear s = cleared s := by
  obtain ⟨a,b,c,d⟩ := w
  rw [clear_bytes]
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at a b c d
  simp (config := {decide := true}) [clearOps,cleared,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,execMoveWide,execStp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,
    Memory.writeSized,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.setMem,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,addWithCarry64_add,writeWords,a,b,c,d]

end Crypto.Kzg.QuotientInDomain.ARM64
