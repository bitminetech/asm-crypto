import Proofs.BlsG2Double.X86Code
import Proofs.BlsClearCofactor.NativeLayout
import Proofs.P256PointMul.X86Linked

set_option autoImplicit false
namespace Crypto.BlsClearCofactor.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (Family LinkedReplay)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsClearCofactorImage
variable [FeatureProfile]

def instructions := if hasADX then x86ADXInstructions else x86Instructions
inductive Image where
  | main

def family (base : Val) : Family Image where
  bytes
    | .main => instructions
  address
    | .main => base
  decoder
    | .main => Crypto.P256.PointMul.X86_64.decodeChunk
  form
    | .main => (Crypto.P256.PointMul.X86_64.family 0).form .main
  observes
    | .main => (Crypto.P256.PointMul.X86_64.family 0).observes .main
  observes_overlay := by
    intro r s mem op
    cases r with
    | main => exact (Crypto.P256.PointMul.X86_64.family 0).observes_overlay .main s mem op
  memory_effect := by
    intro r op form s other data live observed reads
    cases r with
    | main => exact (Crypto.P256.PointMul.X86_64.family 0).memory_effect form s other data live observed reads
  platform := by
    intro r op form s live
    cases r with
    | main => exact (Crypto.P256.PointMul.X86_64.family 0).platform form s live

end Crypto.BlsClearCofactor.X86_64
