import Proofs.KzgBlobToKzgCommitment.ARMCombination
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.G1Lincomb.ARM64

open Crypto.Baseline (Address Region)
open Arm64 (State)
open Session

structure CombinationImage (rom : Rom) (c : Context) : Prop where
  code : (wrapper c.base).CodeLoaded c.entry.mem
  zero : rom (literal c)
  alignedZero : (literal c).base.toNat % 8 = 0
  loaded : Crypto.BlsG1Mul.Standard.RISCV64.InfinityModelLoaded (view c.entry) (literal c).base
  aligned : c.base.toNat % 4 = 0
  imageCanonical : ∀ s : State, SameImage rom c.entry s →
    CanonicalImage rom (receiver c.base .canonical) s
  imageAdd : ∀ s : State, SameImage rom c.entry s →
    s.pc = (receiver c.base .sum) → Add.Code rom (receiver c.base .sum) s

end Crypto.Kzg.G1Lincomb.ARM64
