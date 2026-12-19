import Proofs.Secp256k1Verify.ARMScalarCode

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
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.ARM64 (limbs)

structure Saved (s t : State) : Prop where
  stack : t.sp = s.sp
  digest : t.readReg64 .x20 = s.readReg64 .x20
  signature : t.readReg64 .x21 = s.readReg64 .x21
  output : t.readReg64 .x22 = s.readReg64 .x22
  pool : t.readReg64 .x26 = s.readReg64 .x26
  flag : t.readReg64 .x23 = s.readReg64 .x23
  platform : t.readReg64 .x18 = s.readReg64 .x18
  live : t.status = .Running

theorem Saved.trans {s t u} (p : Saved s t) (q : Saved t u) : Saved s u :=
  ⟨q.stack.trans p.stack,q.digest.trans p.digest,q.signature.trans p.signature,q.output.trans p.output,q.pool.trans p.pool,q.flag.trans p.flag,q.platform.trans p.platform,q.live⟩

structure GateResult (s t : State) (whereTo : BitVec 64) : Prop extends Saved s t where
  words : limbs t = limbs s
  memory : t.mem = s.mem
  pc : t.pc = whereTo

theorem reset_effect (s : State) (live : s.status = .Running) :
    let t := runDecoded resetFlag s
    t.pc = s.pc + 4#64 ∧ t.mem = s.mem ∧
    t.sp = s.sp ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x23 = 0#64 ∧
    t.readReg64 .x18 = s.readReg64 .x18 ∧ t.status = .Running := by
  simp (config := {decide := true}) [resetFlag,runDecoded,execInstWithSvc,execMoveWide,State.writeReg,
    State.writeReg64,State.advancePC,State.readReg64,RegFile.read,RegFile.write,live]

theorem input_saved (src : Source) (s : State) (live : s.status = .Running) (w : ECDH.ARM64.Reads s.mem (s.readReg64 src.base)) :
    Saved s (runDecoded (loadInput src) s) := by
  rw [load_effect src s w]
  constructor <;> simp (config := {decide := true}) [loaded,State.readReg64,State.writeReg64,State.setPC,RegFile.read,RegFile.write,live]

end Crypto.Secp256k1.Verify.ARM64
