import Proofs.Secp256k1Sign.ARMCopyStartCode
import Proofs.Secp256k1Sign.ARMChoiceReplay

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm fragment_replay checkStraightLine_permitted)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

structure CopyStarted (s t : State) : Prop where
  src : t.readReg64 .x13 = t.sp + 712#64
  dst : t.readReg64 .x14 = t.sp + 128#64
  cursor : t.readReg64 .x15 = Copy.offset 8
  pc : t.pc = s.pc + 12#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  saved : ∀ i : BitVec 5, 18#5 ≤ i → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem copy_start_effect (s : State) : CopyStarted s (runDecoded copyStart s) := by
  constructor
  all_goals try
    intro i lo
    have a : i ≠ 13#5 := by bv_omega
    have b : i ≠ 14#5 := by bv_omega
    have c : i ≠ 15#5 := by bv_omega
  all_goals simp (config := {decide := true}) [copyStart,runDecoded,addImm,execInstWithSvc,
    execAddSubImm,execMoveWide,evalAddSub,addWithCarry64_add,State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,Copy.offset,BitVec.add_assoc, *]

theorem copy_start_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents copyStart s = decodedEvents copyStart t := by
  simp [copyStart,decodedEvents,instructionObservation,dataAccesses,addImm,execInstWithSvc,
    execAddSubImm,execMoveWide,evalAddSub,State.writeReg,State.writeReg64,State.advancePC,pc,sp]

theorem copy_start_replay {os base s} (pc : s.pc = base + 0x4c4#64)
    (code : (program os base ()).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (program os base) s (decodedEvents copyStart s) (runDecoded copyStart s) := by
  have ok := copy_start_checked os
  obtain ⟨_,path⟩ := fragment_replay ok pc code ((copy_start_effect s).live.trans live)
  rw [← path.decoded_events]
  exact replay_linked (imageAt := program os base) (routine := ()) path (checkStraightLine_permitted ok)

end Crypto.Secp256k1.Sign.ARM64
