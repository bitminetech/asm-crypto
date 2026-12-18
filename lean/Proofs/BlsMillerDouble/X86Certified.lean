import Proofs.BlsMiller.X86Fragments
import Proofs.BlsMillerDouble.X86Bounds

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000
namespace Crypto.BlsMillerDouble.X86_64

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsMiller.X86_64 (certified)
variable [FeatureProfile]

def checked := certified false (schedule hasADX) arguments

theorem first_certified : checked.valid firstSites 29 343 = true := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

theorem remaining_certified : checked.valid remainingSites 445 781 = true := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

#print axioms first_certified
#print axioms remaining_certified

end Crypto.BlsMillerDouble.X86_64
