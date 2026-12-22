import Proofs.Secp256k1Sign.ARMBlocks
import Proofs.Secp256k1Sign.ARMArgs

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.Secp256k1.PointDouble.ARM64 (move)

open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)

set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private theorem args_listed : ∀ j : Fin 9,
    (argsOffset j,argsFirst j,(args (scalarAt j)).length) ∈ blocks := by decide +kernel

theorem args_public (op : Scalar) {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (args op) s = decodedEvents (args op) t := by
  rcases op with ⟨left,_ | b,dst⟩
  all_goals simp (config := {decide := true}) [args,decodedEvents,instructionObservation,dataAccesses,addImm,move,execInstWithSvc,
    execAddSubImm,evalAddSub,execLogicalShift,evalLogical,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,pc,sp]

theorem args_replay (j : Fin 9) {os base s} (pc : s.pc = base + BitVec.ofNat 64 (argsOffset j))
    (code : (program os base ()).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (program os base) s (decodedEvents (args (scalarAt j)) s)
      (runDecoded (args (scalarAt j)) s) := by
  have h := block_checked os (args_listed j) (args_bytes os j).1
  obtain ⟨_,path⟩ := fragment_replay h pc code ((args_effect _ s).live.trans live)
  rw [← path.decoded_events]
  exact replay_linked (imageAt := program os base) (routine := ()) path (checkStraightLine_permitted h)

end Crypto.Secp256k1.Sign.ARM64
