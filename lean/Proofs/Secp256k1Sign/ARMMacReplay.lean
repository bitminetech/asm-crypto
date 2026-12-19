import Proofs.Secp256k1Sign.ARMMacCopy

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

theorem save_tag_public (key : Bool) {s t : State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (rs : Reads s.mem (s.sp + 392#64)) (rt : Reads t.mem (t.sp + 392#64))
    (ws : WriteBlock s.mem (s.sp + if key then 24#64 else 88#64))
    (wt : WriteBlock t.mem (t.sp + if key then 24#64 else 88#64)) :
    decodedEvents (saveTag key) s = decodedEvents (saveTag key) t := by
  have a := rs 0
  have b := rs 1
  have c := rs 2
  have d := rs 3
  have e := rt 0
  have f := rt 1
  have g := rt 2
  have h := rt 3
  obtain ⟨a1,b1,c1,d1⟩ := ws
  obtain ⟨e1,f1,g1,h1⟩ := wt
  cases key <;> simp [sp,BitVec.add_assoc] at a b c d e f g h a1 b1 c1 d1 e1 f1 g1 h1
  all_goals simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,
    saveTag,addImm,execInstWithSvc,execAddSubImm,evalAddSub,
    addWithCarry64_add,execLdp,execStp,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
    State.readReg,State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,RegFile.write,
    Memory.readSized,Memory.writeSized,State.setMem,BitVec.add_assoc,canWrite_write64, *]

theorem save_tag_replay (j : MacIndex) {os base s}
    (pc : s.pc = base + BitVec.ofNat 64 (returnOffset j))
    (code : (program os base ()).CodeLoaded s.mem) (live : s.status = .Running)
    (r : Reads s.mem (s.sp + 392#64))
    (w : WriteBlock s.mem (s.sp + if replacesKey j then 24#64 else 88#64)) :
    LinkedExecution (program os base) s (decodedEvents (saveTag (replacesKey j)) s)
      (runDecoded (saveTag (replacesKey j)) s) := by
  obtain ⟨bytes,listed,_⟩ := save_tag_bytes os j
  exact replay_piece (block_checked os listed bytes) pc code ((save_tag_effect _ _ r w).live.trans live)

end Crypto.Secp256k1.Sign.ARM64
