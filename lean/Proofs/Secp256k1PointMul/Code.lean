import Models.Secp256k1PointMulImage
import Proofs.P256PointLoad.OtherCallLayout
import Proofs.Poly1305.ARM64Code
import Proofs.P256ModPow.X86Code
import Proofs.X25519Invert.RISCV64Program
import Models.Secp256k1PointAddImage
import Models.Secp256k1PointDoubleImage

namespace Crypto.Secp256k1.PointMul

open Crypto.Poly1305 (linkedLayout)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

namespace ARM64

open Crypto.Keccak256.ARM64 (decodeChunk)
open PointMulImage.ARM64
open Crypto.HMACSHA256 (Flow)

def flow (atPC : Nat) : Arm64.Instr → Option Flow
  | .dataProc2 .W64 .LSRV .. => some .next
  | op => Crypto.Poly1305.ARM64.flow atPC op

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) flow
      0 instructions [(doubleSite, doubleTarget), (addSite, addTarget)] 360 = true := by
  decide +kernel

end ARM64

namespace X86_64

open X86
open PointMulImage.X86_64

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes == #[0x79, 0xa4] then some ⟨.jcc .ns (-92#64), 2⟩
  else (Crypto.P256.ModPow.X86_64.decodeChunk bytes).or
    (Crypto.P256.PointLoad.X86_64.decodeChunk bytes)

theorem layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 instructions [(doubleSite, doubleTarget), (addSite, addTarget)] 503 = true := by
  decide +kernel

end X86_64

namespace RISCV64

open Crypto.X25519.Invert.RISCV64 (Op flow)
open PointMulImage.RISCV64

def decodeChunk (bytes : Array UInt8) : Option Op :=
  if bytes == #[0xb3, 0xd2, 0x32, 0x01] then some (.shiftRight 5 5 19)
  else (Crypto.AES128CTR.RISCV64.decodeChunk bytes).map .core

theorem layout :
    linkedLayout decodeChunk Op.width flow
      0 instructions [(doubleSite, doubleTarget), (addSite, addTarget)] 342 = true := by
  decide +kernel

end RISCV64

end Crypto.Secp256k1.PointMul
