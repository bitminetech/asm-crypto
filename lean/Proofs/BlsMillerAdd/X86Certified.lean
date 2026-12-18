import Proofs.BlsMiller.X86Fragments
import Proofs.BlsMillerAdd.X86Bounds

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000
namespace Crypto.BlsMillerAdd.X86_64

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsMiller.X86_64 (certified)
variable [FeatureProfile]

def checked := certified true (schedule hasADX) arguments

theorem line_certified : checked.valid lineSites 32 297 = true := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

#print axioms line_certified

end Crypto.BlsMillerAdd.X86_64
