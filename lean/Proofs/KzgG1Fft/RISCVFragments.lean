import Proofs.KzgG1Fft.RISCVCode
import Proofs.RISCV64.LinkedExecution

namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.Kzg.G1Fft.Image
set_option maxRecDepth 27000
set_option maxHeartbeats 42000000

def referenceImages : Crypto.RISCV64.Linked.Images Unit where
  bytes := fun _ => riscvInstructions
  address := fun _ => 0
  decoder := fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk

structure Fragments : Prop where
  setupOK : checkFragment referenceImages () 0 setup = true
  reversalCallOK : checkFragment referenceImages () 44 reversalCall = true
  startOK : checkFragment referenceImages () 48 start = true
  stageGuardOK : checkFragment referenceImages () 54 stageGuard = true
  resetOK : checkFragment referenceImages () 58 reset = true
  indicesOK : checkFragment referenceImages () 60 indices = true
  canonicalCallOK : checkFragment referenceImages () 108 canonicalCall = true
  productArgsOK : checkFragment referenceImages () 112 productArgs = true
  productCallOK : checkFragment referenceImages () 118 productCall = true
  negArgsOK : checkFragment referenceImages () 122 negArgs = true
  negCallOK : checkFragment referenceImages () 126 negCall = true
  diffArgsOK : checkFragment referenceImages () 130 diffArgs = true
  diffCallOK : checkFragment referenceImages () 136 diffCall = true
  sumArgsOK : checkFragment referenceImages () 140 sumArgs = true
  sumCallOK : checkFragment referenceImages () 146 sumCall = true
  copyStartOK : checkFragment referenceImages () 150 copyStart = true
  copyOK : checkFragment referenceImages () 158 copy = true
  pairNextOK : checkFragment referenceImages () 174 pairNext = true
  stageNextOK : checkFragment referenceImages () 184 stageNext = true
  leaveOK : checkFragment referenceImages () 192 leave = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

end Crypto.Kzg.G1Fft.RISCV64
