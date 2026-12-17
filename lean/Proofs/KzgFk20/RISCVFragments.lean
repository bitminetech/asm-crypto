import Proofs.KzgFk20.RISCVCode
import Proofs.RISCV64.LinkedExecution

namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.Kzg.Fk20.Image
set_option maxRecDepth 27000
set_option maxHeartbeats 42000000

def referenceImages : Crypto.RISCV64.Linked.Images Unit where
  bytes := fun _ => riscvInstructions
  address := fun _ => 0
  decoder := fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk

structure Fragments : Prop where
  setupOK : checkFragment referenceImages () 0 setup = true
  extendedCallOK : checkFragment referenceImages () 50 extendedCall = true
  shiftStartOK : checkFragment referenceImages () 54 shiftStart = true
  linearArgsOK : checkFragment referenceImages () 64 linearArgs = true
  linearCallOK : checkFragment referenceImages () 140 linearCall = true
  linearNextOK : checkFragment referenceImages () 144 linearNext = true
  padStartOK : checkFragment referenceImages () 154 padStart = true
  padXOK : checkFragment referenceImages () 158 padX = true
  copyXOK : checkFragment referenceImages () 184 copyX = true
  padYOK : checkFragment referenceImages () 202 padY = true
  copyYOK : checkFragment referenceImages () 220 copyY = true
  padZOK : checkFragment referenceImages () 238 padZ = true
  zeroZOK : checkFragment referenceImages () 244 zeroZ = true
  padNextOK : checkFragment referenceImages () 256 padNext = true
  rootsArgsOK : checkFragment referenceImages () 266 rootsArgs = true
  rootsCallOK : checkFragment referenceImages () 288 rootsCall = true
  fftArgsOK : checkFragment referenceImages () 292 fftArgs = true
  fftCallOK : checkFragment referenceImages () 314 fftCall = true
  reversalArgsOK : checkFragment referenceImages () 318 reversalArgs = true
  reversalCallOK : checkFragment referenceImages () 336 reversalCall = true
  proofStartOK : checkFragment referenceImages () 340 proofStart = true
  compressArgsOK : checkFragment referenceImages () 342 compressArgs = true
  compressCallOK : checkFragment referenceImages () 362 compressCall = true
  compressNextOK : checkFragment referenceImages () 366 compressNext = true
  leaveOK : checkFragment referenceImages () 376 leave = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

end Crypto.Kzg.Fk20.RISCV64
