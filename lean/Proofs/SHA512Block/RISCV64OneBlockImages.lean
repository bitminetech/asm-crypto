import Models.SHA512BlocksImage
import Proofs.SHA512Block.RISCV64BlockBoundaries

namespace Crypto.SHA512Block.RISCV64

open Crypto.SHA512Blocks.Image

def blockSaveImage := RISCV64.take 14
def blockGateImage := (RISCV64.drop 15).take 1
def blockHeaderImage := (RISCV64.drop 16).take 2
def blockTailImage := (RISCV64.drop 418).take 2
def blockReturnImage := RISCV64.drop (RISCV64.length - 15)

end Crypto.SHA512Block.RISCV64
