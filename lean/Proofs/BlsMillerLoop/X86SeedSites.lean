import Proofs.BlsMillerLoop.X86SeedSetup

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000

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

def limbSite (acc : Bool) : Nat := if acc then 518 else 393
def clearSite (acc : Bool) : Nat := if acc then 564 else 439
def zeroSite (acc : Bool) : Nat := if acc then 570 else 448
def seedEnd (acc : Bool) : Nat := if acc then 1032 else 490

theorem xy_checks :
    scalarCheck 33 xySetup = true ∧
    scalarCheck 43 (List.replicate 24 copyWord).flatten = true := by decide +kernel

theorem one_checks (acc : Bool) :
    scalarCheck (oneSite acc) (limbSetup acc) = true ∧
    scalarCheck (limbSite acc) ((List.range 6).map copyOneWord).flatten = true ∧
    scalarCheck (clearSite acc) (clearSetup acc) = true ∧
    scalarCheck (zeroSite acc) (List.replicate (clearCount acc) zeroWord).flatten = true := by
  cases acc <;> decide +kernel

theorem seed_sites (acc : Bool) :
    BitVec.ofNat 64 (oneSite acc) + limbWidth acc = BitVec.ofNat 64 (limbSite acc) ∧
    BitVec.ofNat 64 (limbSite acc) + 46#64 = BitVec.ofNat 64 (clearSite acc) ∧
    BitVec.ofNat 64 (clearSite acc) + clearWidth acc = BitVec.ofNat 64 (zeroSite acc) ∧
    BitVec.ofNat 64 (zeroSite acc) + BitVec.ofNat 64 (7 * clearCount acc) =
      BitVec.ofNat 64 (seedEnd acc) := by
  cases acc <;> decide +kernel

theorem xy_allows (a : Authority) (s : X86.Cpu) :
    Grants a xySetup s := by
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem limb_allows (a : Authority) (s : X86.Cpu) (acc : Bool) :
    Grants a (limbSetup acc) s := by
  cases acc <;> exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem clear_allows (a : Authority) (s : X86.Cpu) (acc : Bool) :
    Grants a (clearSetup acc) s := by
  cases acc <;> exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

#print axioms xy_checks
#print axioms one_checks
#print axioms seed_sites
#print axioms xy_allows
#print axioms limb_allows
#print axioms clear_allows

end Crypto.BlsMillerLoop.X86_64
