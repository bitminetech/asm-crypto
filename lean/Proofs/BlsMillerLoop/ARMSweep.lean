import Proofs.BlsMillerLoop.ARMSeedSites
import Proofs.BlsMillerLoop.ARMBump

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)

inductive Sweep where
  | seed | double | addition

def Sweep.bumpAt : Sweep → Nat
  | .seed => 208
  | .double => 516
  | .addition => 608

def Sweep.branchAt : Sweep → Nat
  | .seed => 216
  | .double => 524
  | .addition => 616

def Sweep.repeatAt : Sweep → Nat
  | .seed => 52
  | .double => 456
  | .addition => 544

def Sweep.leaveAt : Sweep → Nat
  | .seed => 220
  | .double => 528
  | .addition => 620

def Sweep.distance : Sweep → Nat
  | .seed => 164
  | .double => 68
  | .addition => 72

def Sweep.jump (phase : Sweep) : Instr :=
  .bCond .NE (-BitVec.ofNat 64 phase.distance)

theorem Sweep.checks (phase : Sweep) :
    checkStraightLine program phase.bumpAt bump = true ∧
    decodeAt program phase.branchAt = some phase.jump ∧
    phase.branchAt < 2^64 := by
  cases phase <;> decide +kernel

theorem Sweep.positions (phase : Sweep) :
    BitVec.ofNat 64 phase.bumpAt + 8#64 = BitVec.ofNat 64 phase.branchAt ∧
    BitVec.ofNat 64 phase.branchAt + 4#64 = BitVec.ofNat 64 phase.leaveAt ∧
    BitVec.ofNat 64 phase.branchAt + (-BitVec.ofNat 64 phase.distance) =
      BitVec.ofNat 64 phase.repeatAt := by
  cases phase <;> decide +kernel

def Sweep.advance (phase : Sweep) (s : Arm64.State) :=
  let t := runDecoded bump s
  execute (phase.jump) t

def Sweep.events (phase : Sweep) (s : Arm64.State) :=
  let t := runDecoded bump s
  decodedEvents bump s ++ [instructionObservation phase.jump t]

#print axioms Sweep.checks
#print axioms Sweep.positions

end Crypto.BlsMillerLoop.ARM64
