import Proofs.Secp256k1LiftX.Code
import Proofs.P256PointLoad.OtherCallLayout
import Proofs.Poly1305.ARM64Code
import Models.Secp256k1ModPowImage

namespace Crypto.Secp256k1.LiftX

open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)

set_option maxRecDepth 28000
set_option maxHeartbeats 9000000

namespace X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (addressArgument moveArgument)
open LiftXImage.X86_64 (instructions mulTarget addTarget subTarget powTarget callSites callIndices)

def calls : List (Nat × Int) :=
  callSites.zip [mulTarget,mulTarget,mulTarget,addTarget,powTarget,mulTarget,mulTarget,subTarget]

theorem calls_link : linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
    0 instructions calls 580 = true := by decide +kernel

theorem nested_offset :
    powTarget + Crypto.Secp256k1.ModPow.X86_64.multiplierOffset = mulTarget := rfl

def atOffset (offset : Nat) : Option Instr :=
  instructionAt (decodeSequence decodeChunk Instr.len (byteLength instructions) 0 instructions) offset

def callArguments : Fin 8 → List Instr
  | 0 => [addressArgument .rdi .rsp 0 4, addressArgument .rsi .r15 72 4,
      moveArgument .rdx .r15, moveArgument .rcx .rbx]
  | 1 => [moveArgument .rdi .rbx, moveArgument .rsi .rbx,
      moveArgument .rdx .r15, addressArgument .rcx .rsp 32 5]
  | 2 => [addressArgument .rdi .rsp 32 5, moveArgument .rsi .rbx,
      moveArgument .rdx .r15, addressArgument .rcx .rsp 96 5]
  | 3 => [addressArgument .rdi .rsp 96 5, ⟨.lea .q .rsi {ripRel := true, disp := 0x13b6}, 7⟩,
      moveArgument .rdx .r15, addressArgument .rcx .rsp 32 5]
  | 4 => [addressArgument .rdi .rsp 32 5, ⟨.lea .q .rsi {ripRel := true, disp := 0x13dd}, 7⟩,
      moveArgument .rdx .r15, addressArgument .rcx .rsp 64 5]
  | 5 => [addressArgument .rdi .rsp 64 5, addressArgument .rsi .rsp 64 5,
      moveArgument .rdx .r15, addressArgument .rcx .rsp 96 5]
  | 6 => [addressArgument .rdi .rsp 64 5, addressArgument .rsi .rsp 128 8,
      moveArgument .rdx .r15, addressArgument .rcx .rsp 96 5]
  | 7 => [addressArgument .rdi .rsp 160 8, addressArgument .rsi .rsp 64 5,
      moveArgument .rdx .r15, addressArgument .rcx .rbx 32 4]

def argumentOffset (i : Fin 8) : Nat := #[139, 158, 177, 198, 223, 248, 379, 501][i]

private def checkArguments (offset : Nat) : List Instr → Bool
  | [] => true
  | op :: tail => decide (atOffset offset = some op) && checkArguments (offset + op.len) tail

theorem arguments_link : ∀ i : Fin 8, checkArguments (argumentOffset i) (callArguments i) = true := by
  decide +kernel

end X86_64
end Crypto.Secp256k1.LiftX
