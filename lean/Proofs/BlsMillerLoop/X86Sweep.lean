import Proofs.BlsMillerLoop.X86SeedSites
import Proofs.BlsMillerLoop.X86Bump

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

inductive Sweep where
  | seed | double | addition

def Sweep.bumpAt : Sweep → Nat
  | .seed => 490
  | .double => 1153
  | .addition => 1261

def Sweep.branchAt : Sweep → Nat
  | .seed => 502
  | .double => 1165
  | .addition => 1273

def Sweep.repeatAt : Sweep → Nat
  | .seed => 33
  | .double => 1086
  | .addition => 1191

def Sweep.leaveAt : Sweep → Nat
  | .seed => 508
  | .double => 1167
  | .addition => 1275

def Sweep.distance : Sweep → Nat
  | .seed => 475
  | .double => 81
  | .addition => 84

def Sweep.width : Sweep → Nat
  | .seed => 6
  | _ => 2

def Sweep.jump (phase : Sweep) : Instr :=
  ⟨.jcc .ne (-BitVec.ofNat 64 phase.distance),phase.width⟩

theorem Sweep.checks (phase : Sweep) :
    scalarCheck phase.bumpAt bump = true ∧
    decodeAt phase.branchAt = some phase.jump ∧
    phase.branchAt < 2^64 ∧
    phase.branchAt + phase.jump.len ≤ byteLength x86Instructions := by
  cases phase <;> decide +kernel

theorem Sweep.positions (phase : Sweep) :
    BitVec.ofNat 64 phase.bumpAt + 12#64 = BitVec.ofNat 64 phase.branchAt ∧
    BitVec.ofNat 64 phase.branchAt + BitVec.ofNat 64 phase.width = BitVec.ofNat 64 phase.leaveAt ∧
    BitVec.ofNat 64 phase.leaveAt + (-BitVec.ofNat 64 phase.distance) =
      BitVec.ofNat 64 phase.repeatAt := by
  cases phase <;> decide +kernel

def Sweep.advance (phase : Sweep) (s : X86.Cpu) :=
  let t := execute bump s
  X86.step phase.jump t

def Sweep.events (phase : Sweep) (s : X86.Cpu) :=
  let t := execute bump s
  observations bump s ++ [(t.rip,phase.jump,[])]

#print axioms Sweep.checks
#print axioms Sweep.positions

end Crypto.BlsMillerLoop.X86_64
