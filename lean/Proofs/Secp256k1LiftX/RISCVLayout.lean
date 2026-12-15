import Proofs.Secp256k1LiftX.Code
import Proofs.P256PointLoad.OtherCallLayout
import Proofs.Poly1305.ARM64Code
import Models.Secp256k1ModPowImage

namespace Crypto.Secp256k1.LiftX

open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)

set_option maxRecDepth 28000
set_option maxHeartbeats 9000000

namespace RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (Op scalar)
open Crypto.P256.PointLoad.RISCV64 (addressArgument moveArgument)
open LiftXImage.RISCV64 (instructions mulTarget addTarget subTarget powTarget callSites callIndices)

def calls : List (Nat × Int) :=
  callSites.zip [mulTarget,mulTarget,mulTarget,addTarget,powTarget,mulTarget,mulTarget,subTarget]

theorem calls_link : linkedLayout decodeChunk Op.width Crypto.Poly1305.RISCV64.flow
    0 instructions calls 710 = true := by decide +kernel

theorem nested_offset :
    powTarget + Crypto.Secp256k1.ModPow.RISCV64.multiplierOffset = mulTarget := rfl

def atOffset (offset : Nat) : Option Op :=
  instructionAt (decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions) offset

def callArguments : Fin 8 → List Op
  | 0 => [moveArgument 10 2, addressArgument 11 27 72 4,
      moveArgument 12 27, moveArgument 13 9]
  | 1 => [moveArgument 10 9, moveArgument 11 9,
      moveArgument 12 27, addressArgument 13 2 32 2]
  | 2 => [addressArgument 10 2 32 2, moveArgument 11 9,
      moveArgument 12 27, addressArgument 13 2 96 2]
  | 3 => [addressArgument 10 2 96 2, scalar (.auipc 11 4096) 4, addressArgument 11 11 (-66#64) 4,
      moveArgument 12 27, addressArgument 13 2 32 2]
  | 4 => [addressArgument 10 2 32 2, scalar (.auipc 11 4096) 4, addressArgument 11 11 (-20#64) 4,
      moveArgument 12 27, addressArgument 13 2 64 2]
  | 5 => [addressArgument 10 2 64 2, addressArgument 11 2 64 2,
      moveArgument 12 27, addressArgument 13 2 96 2]
  | 6 => [addressArgument 10 2 64 2, addressArgument 11 2 128 2,
      moveArgument 12 27, addressArgument 13 2 96 2]
  | 7 => [addressArgument 10 2 160 2, addressArgument 11 2 64 2,
      moveArgument 12 27, addressArgument 13 9 32 4]

def argumentOffset (i : Fin 8) : Nat := #[434, 448, 460, 472, 490, 508, 576, 634][i]

private def checkArguments (offset : Nat) : List Op → Bool
  | [] => true
  | op :: tail => decide (atOffset offset = some op) && checkArguments (offset + op.width) tail

theorem arguments_link : ∀ i : Fin 8, checkArguments (argumentOffset i) (callArguments i) = true := by
  decide +kernel

end RISCV64
end Crypto.Secp256k1.LiftX
