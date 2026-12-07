import Models.RISCV64SailDecodePoly
import Proofs.SHA512Blocks.BoundaryCode

namespace Crypto.SHA512Blocks.RISCV64

open Crypto.Poly1305.RISCV64 (decodeChunk)
open Crypto.RISCV64.SailPort

def countLoadImage := (Image.RISCV64.drop 14).take 1
def statusWriteImage := (Image.RISCV64.drop 420).take 1

theorem countLoad_sailDecode (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk countLoadImage s 0 := by
  sail_decode16 (0x6210#16) in s under profile as polyInstruction
    agrees ((fun i => decodeChunk countLoadImage[i]!) 0)

theorem statusWrite_sailDecode (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt polyInstruction decodeChunk statusWriteImage s 0 := by
  sail_decode16 (0x4501#16) in s under profile as polyInstruction
    agrees ((fun i => decodeChunk statusWriteImage[i]!) 0)

end Crypto.SHA512Blocks.RISCV64
