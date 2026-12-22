import Proofs.Secp256k1Verify.ARMFrameTrace

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)

structure Written (s t : State) : Prop where
  pc : t.pc = s.pc + 8#64
  stack : t.sp = s.sp
  status : t.readReg64 .x0 = 0
  memory : t.mem = s.mem.write64 (s.readReg64 .x22) (s.readReg64 .x23)
  platform : t.readReg64 .x18 = s.readReg64 .x18
  live : t.status = .Running

theorem publish_effect {s : State} (live : s.status = .Running) (access : s.mem.canWrite (s.readReg64 .x22) 8 = true) :
    Written s (runDecoded publish s) := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at access
  constructor <;> simp (config := {decide := true}) [publish,runDecoded,execInstWithSvc,execMoveWide,execStr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,RegFile.write,
    Memory.writeSized,State.setMem,BitVec.add_assoc,access,live]

theorem publish_public {s t : State} (pc : s.pc = t.pc)
    (out : s.readReg64 .x22 = t.readReg64 .x22)
    (sp : s.sp = t.sp) (ws : s.mem.canWrite (s.readReg64 .x22) 8 = true)
    (wt : t.mem.canWrite (t.readReg64 .x22) 8 = true) :
    decodedEvents publish s = decodedEvents publish t := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at out ws wt
  rw [out] at ws
  simp (config := {decide := true}) [publish,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execMoveWide,execStr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,RegFile.write,
    Memory.writeSized,State.setMem,BitVec.add_assoc,pc,out,sp,ws,wt]

end Crypto.Secp256k1.Verify.ARM64
