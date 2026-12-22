import Proofs.Secp256k1Sign.Sites
import Proofs.Secp256k1Sign.RISCVGrants

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.AES128CTR.RISCV64 (aesCall)
open SignImage.RISCV64 (callSites instructions)

set_option maxRecDepth 85000
set_option maxHeartbeats 120000000

def destination : Child → BitVec 64
  | .mac => -9792#64
  | .multiply => 5808
  | .affine => 7328
  | .product => 7680
  | .sum => 8848
  | .power => 7456

def site (i : Fin 14) : Nat := callSites[i.val]'(by exact i.isLt)

def transfer (i : Fin 14) : Op :=
  .core (aesCall (destination (operation i) - BitVec.ofNat 64 (site i)))

theorem transfer_checked (base : Addr) : ∀ i : Fin 14,
    checkFragment (program base) () (site i) [transfer i] = true := by
  change ∀ i : Fin 14, checkFragment (program 0) () (site i) [transfer i] = true
  decide +kernel

end Crypto.Secp256k1.Sign.RISCV64
