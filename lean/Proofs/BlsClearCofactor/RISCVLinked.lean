import Proofs.BlsClearCofactor.NativeLayout
import Proofs.RISCV64.LinkedExecution

namespace Crypto.BlsClearCofactor.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.Linked (Images Replay)
open Crypto.Keccak256 (decodeSequence instructionAt fetchBytes byteLength)
open Crypto.X25519.Invert.RISCV64 (Op)


inductive Image where
  | main

def imagesAt (entry : CPU) : Images Image where
  bytes
    | .main => Crypto.BlsClearCofactorImage.riscvInstructions
  address
    | .main => entry.pc
  decoder
    | .main => Crypto.P256.PointMul.RISCV64.decodeChunk

end Crypto.BlsClearCofactor.RISCV64
