import Proofs.BlsKeyCacheFill.RISCVCode
import Proofs.BlsG1Mul.RISCVStandardAmbient

namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.Linked (Images Loaded Replay)

inductive Part where | main

def imagesAt (entry : CPU) : Images Part where
  bytes _ := Crypto.BlsKeyCacheFill.Image.riscvInstructions
  address _ := entry.pc
  decoder _ := Crypto.P256.PointMul.RISCV64.decodeChunk

end Crypto.BlsKeyCacheFill.RISCV64
