import Proofs.P256Sign.Sites
import Proofs.P256Sign.RISCVGrants

namespace Crypto.P256.Sign.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.AES128CTR.RISCV64 (aesCall)
open SignImage.RISCV64 (callSites instructions)

set_option maxRecDepth 85000
set_option maxHeartbeats 120000000

def destination : Child → BitVec 64
  | .mac => -26336#64
  | .multiply => 5968
  | .affine => 7792
  | .product => 8144
  | .sum => 9312
  | .power => 7920

def site (i : Fin 14) : Nat := callSites[i.val]'(by exact i.isLt)

def transfer (i : Fin 14) : Op :=
  .core (aesCall (destination (operation i) - BitVec.ofNat 64 (site i)))

theorem transfer_checked (base : Addr) : ∀ i : Fin 14,
    checkFragment (program base) () (site i) [transfer i] = true := by
  change ∀ i : Fin 14, checkFragment (program 0) () (site i) [transfer i] = true
  decide +kernel

end Crypto.P256.Sign.RISCV64
