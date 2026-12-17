import Proofs.KzgBlobToKzgCommitment.RISCVCombination
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.G1Lincomb.RISCV64

open Crypto.Baseline (Address Region)
open Crypto.RISCV64 (CPU Addr)
open Session

structure CombinationImage (rom : Rom) (c : Context) : Prop where
  code : Crypto.RISCV64.Linked.Loaded (imagesAt c.base) c.entry.mem
  exec : Crypto.Poly1305.RISCV64.CodeGrants Image.riscvInstructions c.base c.entry
  zero : rom (literal c)
  alignedZero : (literal c).base.toNat % 8 = 0
  loaded : Crypto.BlsG1Mul.Standard.RISCV64.InfinityModelLoaded (view c.entry) (literal c).base
  imageCanonical : ∀ s : CPU, SameImage rom c.entry s →
    CanonicalImage rom (receiver c.base .canonical) s
  imageAdd : ∀ s : CPU, SameImage rom c.entry s →
    s.pc = (receiver c.base .sum) → Add.Code rom (receiver c.base .sum) s

end Crypto.Kzg.G1Lincomb.RISCV64
