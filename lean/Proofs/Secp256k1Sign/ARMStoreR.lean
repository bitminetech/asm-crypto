import Proofs.Secp256k1Sign.ARMStore
import Proofs.Secp256k1Sign.ARMPick

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded canWrite_write64 instructionObservation dataAccesses)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords)
open Crypto.P256.ModPow (limbAt)

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

theorem store_r_effect (s : State) (ptr : s.readReg64 .x19 = s.sp + 776#64)
    (w : WriteBlock s.mem (s.sp + 776#64)) :
    let t := runDecoded storeR s
    t.mem = writeWords s.mem (s.sp + 776#64) (limbAt (limbs s)) 4 ∧
    t.pc = s.pc + 8#64 ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.regs = s.regs := by
  obtain ⟨w0,w1,w2,w3⟩ := w
  change s.regs.regs 19#5 = _ at ptr
  simp [BitVec.add_assoc] at w1 w2 w3
  simp (config := {decide := true}) [storeR,runDecoded,execInstWithSvc,execStp,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,evalAddrMode,Memory.writeSized,State.readReg,State.readReg64,
    State.setMem,State.advancePC,RegFile.read,writeWords,limbAt,limbs,canWrite_write64,BitVec.add_assoc, *]

theorem store_r_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (p : s.readReg64 .x19 = s.sp + 776#64) (q : t.readReg64 .x19 = t.sp + 776#64)
    (ws : WriteBlock s.mem (s.sp + 776#64)) (wt : WriteBlock t.mem (t.sp + 776#64)) :
    decodedEvents storeR s = decodedEvents storeR t := by
  obtain ⟨a,b,c,d⟩ := ws
  obtain ⟨e,f,g,h⟩ := wt
  change s.regs.regs 19#5 = _ at p
  change t.regs.regs 19#5 = _ at q
  simp [sp,BitVec.add_assoc] at a b c d e f g h p
  simp (config := {decide := true}) [storeR,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execStp,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
    State.readReg,State.readReg64,State.advancePC,RegFile.read,Memory.writeSized,State.setMem,
    BitVec.add_assoc,canWrite_write64, *]

end Crypto.Secp256k1.Sign.ARM64
