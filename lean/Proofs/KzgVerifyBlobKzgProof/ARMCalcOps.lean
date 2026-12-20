import Proofs.KzgVerifyBlobKzgProof.ARMCalculation
import Proofs.KzgVerifyBlobKzgProof.ARMArgs

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Wrapper.Follow

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage fragment_replay checkStraightLine_permitted)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Crypto.KzgVerifyBlobKzgProof.Image

open Crypto.BlsExpandMessageXmd.ARM64 (load)

open Crypto.Poly1305.ARM64 (addImm)


def calcPrefix : Calculation → List Instr
  | .challenge => [addImm .x3 .x26 288,move .x0 .x20,move .x1 .x21,
      .addSubImm .W64 .ADD .x2 .x25 33 true,addImm .x2 .x2 3072]
  | .evaluate => [addImm .x3 .x26 320,move .x1 .x25,addImm .x0 .x26 288,
      .addSubImm .W64 .ADD .x2 .x25 33 true,addImm .x2 .x2 3072]


def capacityOp : Calculation → Instr
  | .challenge => .ldrLit .W64 false .x9 (BitVec.ofInt 64 (arm64CapacityDelta - 136))
  | .evaluate => .moveWide .W64 .MOVZ .x9 6 16

def capacityStore : Instr := .str .W64 .x9 (.Offset .x2 0)

theorem calc_checked (c : Calculation) :
    checkStraightLine program (argPC c) (calcPrefix c) = true ∧
    Crypto.Poly1305.ARM64.decodeAt program (argPC c + 20) = some (capacityOp c) ∧
    checkStraightLine program (argPC c + 24) [capacityStore] = true := by
  cases c <;> decide +kernel

#print axioms calc_checked

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Wrapper.Follow
