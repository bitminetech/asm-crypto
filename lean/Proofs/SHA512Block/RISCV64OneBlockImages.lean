import Proofs.SHA512Block.RISCV64BlockBoundaries

namespace Crypto.SHA512Block.RISCV64

open Crypto.SHA512SeedImage.RISCV64 (blocks)

def blockSaveImage := blocks.take 14
def blockGateImage := (blocks.drop 14).take 1
def blockHeaderImage := (blocks.drop 15).take 2
def blockTailImage := (blocks.drop 417).take 2
def blockReturnImage := blocks.drop (blocks.length - 15)

end Crypto.SHA512Block.RISCV64
