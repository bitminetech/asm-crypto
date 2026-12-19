import Proofs.BlsMillerLoop.ARMSeedSetup

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000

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

def limbSite (acc : Bool) : Nat := if acc then 232 else 168
def clearSite (acc : Bool) : Nat := if acc then 256 else 192
def zeroSite (acc : Bool) : Nat := if acc then 260 else 196
def seedEnd (acc : Bool) : Nat := if acc then 392 else 208
def zeroPairs (acc : Bool) : Nat := if acc then 33 else 3

theorem xy_checks :
    checkStraightLine program 52 xySetup = true ∧
    checkStraightLine program 60 (List.replicate 12 pairCopy).flatten = true := by decide +kernel

theorem one_checks (acc : Bool) :
    checkStraightLine program (oneSite acc) (limbSetup acc) = true ∧
    checkStraightLine program (limbSite acc) (List.replicate 3 pairCopy).flatten = true ∧
    checkStraightLine program (clearSite acc) (clearSetup acc) = true ∧
    checkStraightLine program (zeroSite acc) (List.replicate (zeroPairs acc) zeroPair) = true := by
  cases acc <;> decide +kernel

theorem seed_sites (acc : Bool) :
    BitVec.ofNat 64 (oneSite acc) + limbWidth acc = BitVec.ofNat 64 (limbSite acc) ∧
    BitVec.ofNat 64 (limbSite acc) + 24#64 = BitVec.ofNat 64 (clearSite acc) ∧
    BitVec.ofNat 64 (clearSite acc) + clearWidth acc = BitVec.ofNat 64 (zeroSite acc) ∧
    BitVec.ofNat 64 (zeroSite acc) + BitVec.ofNat 64 (4 * zeroPairs acc) =
      BitVec.ofNat 64 (seedEnd acc) := by
  cases acc <;> decide +kernel

#print axioms xy_checks
#print axioms one_checks
#print axioms seed_sites

end Crypto.BlsMillerLoop.ARM64
