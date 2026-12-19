import Proofs.Secp256k1Verify.Sites
import Proofs.Secp256k1Sign.RISCVGrants

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.AES128CTR.RISCV64 (aesCall)
open VerifyImage.RISCV64 (callSites instructions)

set_option maxRecDepth 85000
set_option maxHeartbeats 120000000

def program (base : Addr) : Crypto.RISCV64.Linked.Images Unit where
  bytes _ := instructions
  address _ := base
  decoder _ := ECDH.RISCV64.decodeChunk

def span (start count : Nat) : List Op :=
  (((instructions.drop start).take count).mapM ECDH.RISCV64.decodeChunk).getD []

def destination : Child → BitVec 64
  | .lift => 1872
  | .multiply => 2592
  | .affine => 4112
  | .product => 4464
  | .addition => 2944
  | .power => 4240

def site (i : Fin 13) : Nat := callSites[i.val]'(by exact i.isLt)

def transfer (i : Fin 13) : Op :=
  .core (aesCall (destination (operation i) - BitVec.ofNat 64 (site i)))

theorem transfer_checked (base : Addr) : ∀ i : Fin 13,
    checkFragment (program base) () (site i) [transfer i] = true := by
  change ∀ i : Fin 13, checkFragment (program 0) () (site i) [transfer i] = true
  decide +kernel

end Crypto.Secp256k1.Verify.RISCV64
