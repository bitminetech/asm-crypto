import Proofs.Secp256k1Sign.ARMMacSetup

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open SignImage.ARM64 (instructions)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)

set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

private theorem replay_piece {os base s off ops}
    (ok : checkStraightLine (routineImage (instructions os)) off ops = true)
    (pc : State.pc s = base + BitVec.ofNat 64 off)
    (code : (program os base ()).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    LinkedExecution (program os base) s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨_,path⟩ := fragment_replay ok pc code live
  rw [← path.decoded_events]
  exact replay_linked (imageAt := program os base) (routine := ()) path (checkStraightLine_permitted ok)

open ECDH.ARM64 (Reads)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)

open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_add canWrite_write64)
open Crypto.Poly1305.ARM64 (addImm)

theorem setup_mac_public (kind : HeaderKind) {s t : State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (ws : MacWrites s) (wt : MacWrites t) :
    decodedEvents (setupMac kind) s = decodedEvents (setupMac kind) t := by
  obtain ⟨al,sep,len,cap⟩ := ws
  obtain ⟨al',sep',len',cap'⟩ := wt
  unfold State.spAligned at al al'
  simp only [sp] at al sep len cap
  cases kind <;> simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,
    setupMac,addImm,execInstWithSvc,execMoveWide,execAddSubImm,evalAddSub,addWithCarry64_add,execStr,
    State.spAligned,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    State.readReg,State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,RegFile.write,
    Memory.writeSized,State.setMem,BitVec.add_assoc,canWrite_write64,Crypto.ARM64.Imported.canWrite_write8, *]

theorem setup_mac_replay (j : MacIndex) {os base s}
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset j))
    (code : (program os base ()).CodeLoaded s.mem) (live : s.status = .Running)
    (w : MacWrites s) :
    LinkedExecution (program os base) s (decodedEvents (setupMac (macKind j)) s)
      (runDecoded (setupMac (macKind j)) s) := by
  obtain ⟨bytes,listed,_⟩ := setup_mac_bytes os j
  exact replay_piece (block_checked os listed bytes) pc code ((setup_mac_effect _ _ w).live.trans live)

end Crypto.Secp256k1.Sign.ARM64
