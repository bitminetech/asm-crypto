import Models.Secp256k1DecompressImage
import Proofs.P256PointLoad.Decode
import Proofs.Secp256k1PointMul.Code

namespace Crypto.Secp256k1.Decompress

open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)

set_option maxRecDepth 70000
set_option maxHeartbeats 42000000

namespace ARM64

open Arm64
open Crypto.Keccak256.ARM64 (decodeChunk)
open DecompressImage.ARM64

def span (start count : Nat) : List Instr :=
  (((instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength instructions) 0 instructions)

theorem linked_layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 instructions [(liftSite, liftTarget), (affineSite, affineTarget)] 176 = true := by
  decide +kernel

end ARM64

namespace X86_64

open X86
open DecompressImage.X86_64

def decodeChunk := Crypto.P256.PointLoad.X86_64.decodeChunk

def span (start count : Nat) : List Instr :=
  (((instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Instr.len (byteLength instructions) 0 instructions)

theorem linked_layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 instructions [(liftSite, liftTarget), (affineSite, affineTarget)] 210 = true := by
  decide +kernel

end X86_64

namespace RISCV64

open Crypto.X25519.Invert.RISCV64 (Op flow)
open DecompressImage.RISCV64

def decodeChunk (bytes : Array UInt8) : Option Op :=
  (Crypto.AES128CTR.RISCV64.decodeChunk bytes).map .core

def span (start count : Nat) : List Op :=
  (((instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions)

theorem linked_layout :
    linkedLayout decodeChunk Op.width flow
      0 instructions [(liftSite, liftTarget), (affineSite, affineTarget)] 610 = true := by
  decide +kernel

end RISCV64

end Crypto.Secp256k1.Decompress
