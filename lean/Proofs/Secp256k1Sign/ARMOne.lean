import Proofs.Secp256k1Sign.Literal
import Proofs.Secp256k1Sign.ARMMacCopy
import Proofs.Secp256k1Sign.ARMBlocks

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64 instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open ECDH.ARM64 (Reads)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

open Crypto.HMACSHA256.ARM64 (writeWords)

def storeOne : List Instr :=
  [addImm .x13 .sp 936,.moveWide .W64 .MOVZ .x9 1 0,
   .stp .W64 .x9 .xzr (.Offset .x13 0),.stp .W64 .xzr .xzr (.Offset .x13 16)]

theorem one_bytes (os) : span os 66 4 = storeOne := by cases os <;> decide +kernel

structure OneReady (s t : State) : Prop where
  memory : t.mem = putOne s.mem (s.sp)
  pc : t.pc = s.pc + 16#64
  stack : t.sp = s.sp
  live : t.status = s.status
  saved : ∀ i : BitVec 5, 18#5 ≤ i → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem one_effect (s : State) (w : WriteBlock s.mem (s.sp + 936#64)) :
    OneReady s (runDecoded storeOne s) := by
  obtain ⟨a,b,c,d⟩ := w
  simp [BitVec.add_assoc] at a b c d
  constructor
  all_goals try
    intro i hi
    have n9 : i ≠ 9#5 := by bv_omega
    have n13 : i ≠ 13#5 := by bv_omega
  all_goals simp (config := {decide := true}) [storeOne,putOne,oneWord,writeWords,runDecoded,addImm,
    execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,execMoveWide,execStp,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,evalAddrMode,State.readReg,State.readReg64,State.writeReg64,
    State.writeReg,State.advancePC,RegFile.read,RegFile.write,Memory.writeSized,
    State.setMem,BitVec.add_assoc,canWrite_write64, *]

theorem one_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (ws : WriteBlock s.mem (s.sp + 936#64)) (wt : WriteBlock t.mem (t.sp + 936#64)) :
    decodedEvents storeOne s = decodedEvents storeOne t := by
  obtain ⟨a,b,c,d⟩ := ws
  obtain ⟨e,f,g,h⟩ := wt
  simp [sp,BitVec.add_assoc] at a b c d e f g h
  simp (config := {decide := true}) [storeOne,decodedEvents,instructionObservation,dataAccesses,addImm,
    execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,execMoveWide,execStp,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,evalAddrMode,State.readReg,State.readReg64,State.writeReg64,
    State.writeReg,State.advancePC,RegFile.read,RegFile.write,Memory.writeSized,
    State.setMem,BitVec.add_assoc,canWrite_write64, *]

end Crypto.Secp256k1.Sign.ARM64
