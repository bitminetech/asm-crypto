import Proofs.KzgFft.RISCVCode
import Proofs.KzgFft.RISCVReplay

namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Kzg.Fft.RISCV64.Linked (checkFragment)
open Crypto.Kzg.Fft.Image
set_option maxRecDepth 27000
set_option maxHeartbeats 42000000

def referenceImages : Crypto.Kzg.Fft.RISCV64.Linked.Images Unit where
  bytes := fun _ => riscvInstructions
  address := fun _ => 0
  decoder := fun _ => decodeChunk

structure Fragments : Prop where
  setupOK : checkFragment referenceImages () 0 setup = true
  reversalCallOK : checkFragment referenceImages () 48 reversalCall = true
  startOK : checkFragment referenceImages () 52 start = true
  stageGuardOK : checkFragment referenceImages () 58 stageGuard = true
  resetOK : checkFragment referenceImages () 62 reset = true
  indicesOK : checkFragment referenceImages () 64 indices = true
  directionOK : checkFragment referenceImages () 102 direction = true
  invertIndexOK : checkFragment referenceImages () 106 invertIndex = true
  productArgsOK : checkFragment referenceImages () 118 productArgs = true
  productCallOK : checkFragment referenceImages () 132 productCall = true
  diffArgsOK : checkFragment referenceImages () 136 diffArgs = true
  diffCallOK : checkFragment referenceImages () 150 diffCall = true
  sumArgsOK : checkFragment referenceImages () 154 sumArgs = true
  sumCallOK : checkFragment referenceImages () 164 sumCall = true
  copyOK : checkFragment referenceImages () 168 copy = true
  pairNextOK : checkFragment referenceImages () 200 pairNext = true
  stageNextOK : checkFragment referenceImages () 210 stageNext = true
  inverseGuardOK : checkFragment referenceImages () 218 inverseGuard = true
  halfWriteOK : checkFragment referenceImages () 222 halfWrite = true
  doubleArgsOK : checkFragment referenceImages () 244 doubleArgs = true
  doubleCallOK : checkFragment referenceImages () 250 doubleCall = true
  scaleStartOK : checkFragment referenceImages () 254 scaleStart = true
  scaleArgsOK : checkFragment referenceImages () 256 scaleArgs = true
  scaleCallOK : checkFragment referenceImages () 266 scaleCall = true
  scaleCopyOK : checkFragment referenceImages () 270 scaleCopy = true
  scaleNextOK : checkFragment referenceImages () 300 scaleNext = true
  leaveOK : checkFragment referenceImages () 306 leave = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

end Crypto.Kzg.Fft.RISCV64
