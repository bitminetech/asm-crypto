import Proofs.P256Verify.ARMBoundR
import Proofs.P256Verify.ARMBoundS
import Proofs.P256Verify.ARMZero
import Proofs.P256Verify.ARMVerdict

namespace Crypto.P256.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Poly1305.ARM64 (addImm)
open ECDH.ARM64 (Reads)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.Kzg.FrFromDigest (digestWords)

theorem advance_effect (s : State) :
    runDecoded advanceSig s = (s.writeReg64 .x15 (s.readReg64 .x21 + 32#64)).setPC (s.pc + 4#64) := by
  simp (config := {decide := true}) [advanceSig,addImm,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    Crypto.ARM64.Imported.addWithCarry64_add,State.readReg,State.writeReg,State.writeReg64,State.readReg64,
    RegFile.read,RegFile.write,State.setPC,State.advancePC]

end Crypto.P256.Verify.ARM64
