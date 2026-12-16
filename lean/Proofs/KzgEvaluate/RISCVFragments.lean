import Proofs.KzgEvaluate.RISCVCode
import Proofs.RISCV64.LinkedExecution

namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.Kzg.Evaluate.Image
set_option maxRecDepth 27000
set_option maxHeartbeats 42000000

def referenceImages : Crypto.RISCV64.Linked.Images Unit where
  bytes := fun _ => riscvInstructions
  address := fun _ => 0
  decoder := fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk

structure Fragments : Prop where
  setupOK : checkFragment referenceImages () 0 setup = true
  domainCallOK : checkFragment referenceImages () 54 domainCall = true
  startOK : checkFragment referenceImages () 58 start = true
  compareOK : checkFragment referenceImages () 60 compare = true
  hitCopyOK : checkFragment referenceImages () 100 hitCopy = true
  hitExitOK : checkFragment referenceImages () 122 hitExit = true
  scanNextOK : checkFragment referenceImages () 124 scanNext = true
  rewindOK : checkFragment referenceImages () 132 rewind = true
  subArgsOK : checkFragment referenceImages () 134 subArgs = true
  subCallOK : checkFragment referenceImages () 146 subCall = true
  nextOK : checkFragment referenceImages () 150 next = true
  batchArgsOK : checkFragment referenceImages () 158 batchArgs = true
  batchCallOK : checkFragment referenceImages () 170 batchCall = true
  clearOK : checkFragment referenceImages () 174 clear = true
  scaleArgsOK : checkFragment referenceImages () 192 scaleArgs = true
  scaleCallOK : checkFragment referenceImages () 204 scaleCall = true
  weightArgsOK : checkFragment referenceImages () 208 weightArgs = true
  weightCallOK : checkFragment referenceImages () 218 weightCall = true
  addArgsOK : checkFragment referenceImages () 222 addArgs = true
  addCallOK : checkFragment referenceImages () 228 addCall = true
  copyOK : checkFragment referenceImages () 232 copy = true
  advanceOK : checkFragment referenceImages () 256 advance = true
  exponentOK : checkFragment referenceImages () 264 exponent = true
  powerArgsOK : checkFragment referenceImages () 274 powerArgs = true
  powerCallOK : checkFragment referenceImages () 280 powerCall = true
  minusArgsOK : checkFragment referenceImages () 284 minusArgs = true
  minusCallOK : checkFragment referenceImages () 290 minusCall = true
  factorArgsOK : checkFragment referenceImages () 294 factorArgs = true
  factorCallOK : checkFragment referenceImages () 300 factorCall = true
  reciprocalOK : checkFragment referenceImages () 304 reciprocal = true
  finishArgsOK : checkFragment referenceImages () 316 finishArgs = true
  finishCallOK : checkFragment referenceImages () 322 finishCall = true
  leaveOK : checkFragment referenceImages () 326 leave = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

end Crypto.Kzg.Evaluate.RISCV64
