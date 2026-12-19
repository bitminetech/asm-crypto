import Proofs.BlsMillerLoop.RISCVSeedSites
import Proofs.BlsMillerLoop.RISCVBump

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)

inductive Sweep where
  | seed | double | addition

def Sweep.bumpAt : Sweep → Nat
  | .seed => 120
  | .double => 320
  | .addition => 320

def Sweep.branchAt : Sweep → Nat
  | .seed => 126
  | .double => 326
  | .addition => 326

def Sweep.repeatAt : Sweep → Nat
  | .seed => 40
  | .double => 248
  | .addition => 248

def Sweep.leaveAt : Sweep → Nat
  | .seed => 130
  | .double => 330
  | .addition => 330

def Sweep.distance : Sweep → Nat
  | .seed => 86
  | .double => 78
  | .addition => 78

def Sweep.jump (phase : Sweep) : Op :=
  scalar (.branch .ne 24 0 (-BitVec.ofNat 64 phase.distance)) 4

theorem Sweep.checks (phase : Sweep) :
    checkFragment phase.bumpAt bump = true ∧
    decodeAt phase.branchAt = some phase.jump ∧
    phase.branchAt < 2^64 ∧
    phase.branchAt + 4 ≤ byteLength riscvInstructions + 2 ∧ phase.branchAt % 2 = 0 := by
  cases phase <;> decide +kernel

theorem Sweep.positions (phase : Sweep) :
    BitVec.ofNat 64 phase.bumpAt + 6#64 = BitVec.ofNat 64 phase.branchAt ∧
    BitVec.ofNat 64 phase.branchAt + 4#64 = BitVec.ofNat 64 phase.leaveAt ∧
    BitVec.ofNat 64 phase.branchAt + (-BitVec.ofNat 64 phase.distance) =
      BitVec.ofNat 64 phase.repeatAt := by
  cases phase <;> decide +kernel

def Sweep.advance (phase : Sweep) (s : Crypto.RISCV64.CPU) :=
  let t := execute bump s
  phase.jump.step t

def Sweep.events (phase : Sweep) (s : Crypto.RISCV64.CPU) :=
  let t := execute bump s
  observations bump s ++ [phase.jump.accesses t]

#print axioms Sweep.checks
#print axioms Sweep.positions

end Crypto.BlsMillerLoop.RISCV64
