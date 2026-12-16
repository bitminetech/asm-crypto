import Proofs.KzgQuotientInDomain.RISCVCode
import Proofs.RISCV64.LinkedExecution

namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.Kzg.QuotientInDomain.Image
set_option maxRecDepth 27000
set_option maxHeartbeats 42000000

def referenceImages : Crypto.RISCV64.Linked.Images Unit where
  bytes := fun _ => riscvInstructions
  address := fun _ => 0
  decoder := fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk

structure Fragments : Prop where
  setupOK : checkFragment referenceImages () 0 setup = true
  domainCallOK : checkFragment referenceImages () 56 domainCall = true
  startOK : checkFragment referenceImages () 60 start = true
  subArgsOK : checkFragment referenceImages () 62 subArgs = true
  subCallOK : checkFragment referenceImages () 72 subCall = true
  mulArgsOK : checkFragment referenceImages () 76 mulArgs = true
  mulCallOK : checkFragment referenceImages () 86 mulCall = true
  nextOK : checkFragment referenceImages () 90 next = true
  batchArgsOK : checkFragment referenceImages () 98 batchArgs = true
  batchCallOK : checkFragment referenceImages () 110 batchCall = true
  clearOK : checkFragment referenceImages () 114 clear = true
  diffArgsOK : checkFragment referenceImages () 132 diffArgs = true
  diffCallOK : checkFragment referenceImages () 148 diffCall = true
  scaleArgsOK : checkFragment referenceImages () 152 scaleArgs = true
  scaleCallOK : checkFragment referenceImages () 158 scaleCall = true
  weightArgsOK : checkFragment referenceImages () 162 weightArgs = true
  weightCallOK : checkFragment referenceImages () 172 weightCall = true
  addArgsOK : checkFragment referenceImages () 176 addArgs = true
  addCallOK : checkFragment referenceImages () 182 addCall = true
  copyOK : checkFragment referenceImages () 186 copy = true
  advanceOK : checkFragment referenceImages () 210 advance = true
  finishOK : checkFragment referenceImages () 218 finish = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

end Crypto.Kzg.QuotientInDomain.RISCV64
