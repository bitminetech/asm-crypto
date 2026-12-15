import Proofs.Secp256k1LiftX.Code
import Proofs.P256PointLoad.OtherCallLayout
import Proofs.Poly1305.ARM64Code
import Models.Secp256k1ModPowImage

namespace Crypto.Secp256k1.LiftX

open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)

set_option maxRecDepth 28000
set_option maxHeartbeats 9000000

namespace ARM64

open Arm64 (Instr Reg)
open LiftXImage.ARM64 (instructions mulTarget addTarget subTarget powTarget callSites callIndices)

def calls : List (Nat × Int) :=
  callSites.zip [mulTarget,mulTarget,mulTarget,addTarget,powTarget,mulTarget,mulTarget,subTarget]

def flow (site : Nat) (op : Instr) : Option Crypto.HMACSHA256.Flow :=
  match op with
  | .tbz _ _ _ _ disp => some (.branch ((site : Int) + disp.toInt))
  | _ => Crypto.Poly1305.ARM64.flow site op

theorem calls_link : linkedLayout decodeChunk (fun _ => 4) flow
    0 instructions calls 472 = true := by decide +kernel

theorem nested_offset :
    powTarget + Crypto.Secp256k1.ModPow.ARM64.multiplierOffset = mulTarget := rfl

def atOffset (offset : Nat) : Option Instr :=
  instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength instructions) 0 instructions) offset

def moveArgument (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def addressArgument (dst src : Reg) (offset : BitVec 12) : Instr :=
  .addSubImm .W64 .ADD dst src offset false

def callArguments : Fin 8 → List Instr
  | 0 => [addressArgument .x0 .sp 0, addressArgument .x1 .x28 72,
      moveArgument .x2 .x28, moveArgument .x3 .x19]
  | 1 => [moveArgument .x0 .x19, moveArgument .x1 .x19,
      moveArgument .x2 .x28, addressArgument .x3 .sp 32]
  | 2 => [addressArgument .x0 .sp 32, moveArgument .x1 .x19,
      moveArgument .x2 .x28, addressArgument .x3 .sp 96]
  | 3 => [addressArgument .x0 .sp 96, .adr false .x1 3996#64,
      moveArgument .x2 .x28, addressArgument .x3 .sp 32]
  | 4 => [addressArgument .x0 .sp 32, .adr false .x1 4040#64,
      moveArgument .x2 .x28, addressArgument .x3 .sp 64]
  | 5 => [addressArgument .x0 .sp 64, addressArgument .x1 .sp 64,
      moveArgument .x2 .x28, addressArgument .x3 .sp 96]
  | 6 => [addressArgument .x0 .sp 64, addressArgument .x1 .sp 128,
      moveArgument .x2 .x28, addressArgument .x3 .sp 96]
  | 7 => [addressArgument .x0 .sp 160, addressArgument .x1 .sp 64,
      moveArgument .x2 .x28, addressArgument .x3 .x19 32]

def argumentOffset (i : Fin 8) : Nat := #[132, 152, 172, 192, 212, 232, 328, 396][i]

private def checkArguments (offset : Nat) : List Instr → Bool
  | [] => true
  | op :: tail => decide (atOffset offset = some op) && checkArguments (offset + 4) tail

theorem arguments_link : ∀ i : Fin 8, checkArguments (argumentOffset i) (callArguments i) = true := by
  decide +kernel

end ARM64
end Crypto.Secp256k1.LiftX
