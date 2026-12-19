import Proofs.BlsMillerLoop.RISCVSeedSetup

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)

def limbSite (acc : Bool) : Nat := if acc then 146 else 84
def clearSite (acc : Bool) : Nat := if acc then 164 else 102
def zeroSite (acc : Bool) : Nat := if acc then 172 else 108
def seedEnd (acc : Bool) : Nat := if acc then 184 else 120

theorem xy_checks :
    checkFragment 40 xySetup = true ∧
    checkFragment 48 copyCycle = true := by decide +kernel

theorem one_checks (acc : Bool) :
    checkFragment (oneSite acc) (limbSetup acc) = true ∧
    checkFragment (limbSite acc) copyCycle = true ∧
    checkFragment (clearSite acc) (clearSetup acc) = true ∧
    checkFragment (zeroSite acc) zeroCycle = true := by
  cases acc <;> decide +kernel

theorem seed_sites (acc : Bool) :
    BitVec.ofNat 64 (oneSite acc) + limbWidth acc = BitVec.ofNat 64 (limbSite acc) ∧
    BitVec.ofNat 64 (limbSite acc) + 18#64 = BitVec.ofNat 64 (clearSite acc) ∧
    BitVec.ofNat 64 (clearSite acc) + clearWidth acc = BitVec.ofNat 64 (zeroSite acc) ∧
    BitVec.ofNat 64 (zeroSite acc) + 12#64 =
      BitVec.ofNat 64 (seedEnd acc) := by
  cases acc <;> decide +kernel

theorem xy_allows (s : Crypto.RISCV64.CPU) :
    DataGrants xySetup s := by
  exact ⟨rfl, rfl, rfl, trivial⟩

theorem limb_allows (s : Crypto.RISCV64.CPU) (acc : Bool) :
    DataGrants (limbSetup acc) s := by
  cases acc <;> exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem clear_allows (s : Crypto.RISCV64.CPU) (acc : Bool) :
    DataGrants (clearSetup acc) s := by
  cases acc <;> exact ⟨rfl, rfl, trivial⟩

#print axioms xy_checks
#print axioms one_checks
#print axioms seed_sites
#print axioms xy_allows
#print axioms limb_allows
#print axioms clear_allows

end Crypto.BlsMillerLoop.RISCV64
