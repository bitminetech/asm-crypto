import Proofs.Secp256k1Verify.ARMHalf

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.Kzg.FrFromBytes (borrow_limbs)
open Sign.ARM64 (compareScalar)
private theorem take_s (s : State) :
    runDecoded [.bCond .CC 536] s = s.setPC (s.pc + if s.pstate.c then 4#64 else 536#64) := by
  cases h : s.pstate.c <;> simp [runDecoded,execInstWithSvc,ConditionHolds,State.advancePC,State.setPC,h]


attribute [local irreducible] runDecoded

theorem boundS_effect (s : State) (live : s.status = .Running)
    (read : ECDH.ARM64.Reads s.mem (s.pc + 4924#64))
    (half : (readLimbs s.mem (s.pc + 4924#64)).value = order / 2) :
    GateResult s (runDecoded boundS s)
      (s.pc + if order / 2 < (limbs s).value then 564#64 else 32#64) := by
  let t := runDecoded (loadHalf ++ compareScalar) s
  obtain ⟨c,k⟩ := half_effect s read live
  have flag : t.pstate.c = false ↔ order / 2 < (limbs s).value := by
    rw [k,Bool.not_eq_false',borrow_limbs,half]
  rw [boundS,run_append,take_s]
  refine ⟨⟨c.stack,c.digest,c.signature,c.output,c.pool,c.flag,c.platform,c.live⟩,c.words,c.memory,?_⟩
  change t.pc + (if t.pstate.c then 4#64 else 536#64) = _
  simp only [t]
  simp only [← flag,c.pc]
  cases (runDecoded (loadHalf ++ compareScalar) s).pstate.c <;> simp [BitVec.add_assoc]

end Crypto.Secp256k1.Verify.ARM64
