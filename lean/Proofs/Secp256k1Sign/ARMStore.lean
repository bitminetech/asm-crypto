import Proofs.Secp256k1Sign.ARMLow
import Proofs.Secp256k1Sign.ARMBlocks
import Proofs.P256ModPow.WordBits

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords)
open Crypto.P256.ModPow.ARM64 (fixedRegisters paired_flow operations checkedFlow)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.P256.ModPow (limbAt)

set_option maxRecDepth 22000
set_option maxHeartbeats 4300000

open Crypto.Poly1305.ARM64 (addImm)
open Crypto.ARM64.Imported (instructionObservation dataAccesses)

def storeWords (off : BitVec 12) : List Instr :=
  [addImm .x15 .sp off,.stp .W64 .x9 .x10 (.Offset .x15 0),
   .stp .W64 .x11 .x12 (.Offset .x15 16)]

def storeR : List Instr :=
  [.stp .W64 .x9 .x10 (.Offset .x19 0),.stp .W64 .x11 .x12 (.Offset .x19 16)]

theorem store_bytes (os) :
    span os 31 3 = storeWords 424 ∧
    span os 50 3 = storeWords 456 ∧
    span os 216 3 = storeWords 488 ∧
    span os 245 2 = storeR ∧
    span os 292 6 = fetchWords 808 ++ storeWords 744 := by
  cases os <;> decide +kernel

structure Staged (off : BitVec 12) (s t : State) : Prop where
  memory : t.mem = writeWords (s.mem) (s.sp + off.zeroExtend 64) (limbAt (limbs s)) 4
  pc : t.pc = s.pc + 12#64
  live : t.status = s.status
  stack : t.sp = s.sp
  saved : ∀ i : BitVec 5, i ≠ 15#5 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem store_effect (off : BitVec 12) (s : State) (w : WriteBlock s.mem (s.sp + off.zeroExtend 64)) :
    Staged off s (runDecoded (storeWords off) s) := by
  obtain ⟨w0,w1,w2,w3⟩ := w
  simp [BitVec.add_assoc] at w1 w2 w3
  constructor
  all_goals try intro i ne
  all_goals simp (config := {decide := true}) [storeWords,runDecoded,addImm,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,execStp,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
    Memory.writeSized,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setMem,State.advancePC,
    RegFile.read,RegFile.write,writeWords,limbAt,limbs,canWrite_write64,BitVec.add_assoc, *]

theorem store_public (off : BitVec 12) {s t : State} (pc : s.pc = t.pc)
    (sp : s.sp = t.sp)
    (ws : WriteBlock s.mem (s.sp + off.zeroExtend 64))
    (wt : WriteBlock t.mem (t.sp + off.zeroExtend 64)) :
    decodedEvents (storeWords off) s = decodedEvents (storeWords off) t := by
  obtain ⟨a,b,c,d⟩ := ws
  obtain ⟨e,f,g,h⟩ := wt
  simp [sp,BitVec.add_assoc] at a b c d e f g h
  simp (config := {decide := true}) [storeWords,addImm,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,execStp,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,evalAddrMode,State.readReg,State.readReg64,State.writeReg64,State.writeReg,State.advancePC,
    RegFile.read,RegFile.write,Memory.writeSized,State.setMem,BitVec.add_assoc,canWrite_write64, *]

end Crypto.Secp256k1.Sign.ARM64
