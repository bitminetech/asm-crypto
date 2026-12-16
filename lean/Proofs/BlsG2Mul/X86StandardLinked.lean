import Proofs.BlsG2Mul.NativeLayout
import Proofs.P256PointMul.X86Linked

set_option autoImplicit false
namespace Crypto.BlsG2Mul.Standard.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (Family LinkedReplay)

def addBase (base : Val) := base + BitVec.ofInt 64 Crypto.BlsG2MulProfileImage.x86AddDelta
def doubleBase (base : Val) := base + BitVec.ofInt 64 Crypto.BlsG2MulProfileImage.x86DoubleDelta

inductive Image where
  | main

def family (base : Val) : Family Image where
  bytes
    | .main => Crypto.BlsG2MulProfileImage.x86Instructions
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

end Crypto.BlsG2Mul.Standard.X86_64
