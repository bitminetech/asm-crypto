import Proofs.KzgProofImpl.RISCVCode
import Proofs.RISCV64.LinkedExecution

namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.Kzg.ProofImpl.Image
set_option maxRecDepth 27000
set_option maxHeartbeats 42000000

def referenceImages : Crypto.RISCV64.Linked.Images Unit where
  bytes := fun _ => riscvInstructions
  address := fun _ => 0
  decoder := fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk

structure Fragments : Prop where
  setupOK : checkFragment referenceImages () 0 setup = true
  evaluateCallOK : checkFragment referenceImages () 60 evaluateCall = true
  domainArgsOK : checkFragment referenceImages () 64 domainArgs = true
  domainCallOK : checkFragment referenceImages () 66 domainCall = true
  startOK : checkFragment referenceImages () 70 start = true
  shiftArgsOK : checkFragment referenceImages () 72 shiftArgs = true
  shiftCallOK : checkFragment referenceImages () 92 shiftCall = true
  denArgsOK : checkFragment referenceImages () 96 denArgs = true
  denCallOK : checkFragment referenceImages () 112 denCall = true
  nextOK : checkFragment referenceImages () 116 next = true
  batchArgsOK : checkFragment referenceImages () 124 batchArgs = true
  batchCallOK : checkFragment referenceImages () 148 batchCall = true
  rewindOK : checkFragment referenceImages () 152 rewind = true
  probeStartOK : checkFragment referenceImages () 154 probeStart = true
  probeWordOK : checkFragment referenceImages () 174 probeWord = true
  probeOK : checkFragment referenceImages () 190 probe = true
  hitArgsOK : checkFragment referenceImages () 194 hitArgs = true
  hitCallOK : checkFragment referenceImages () 226 hitCall = true
  skipOK : checkFragment referenceImages () 230 skip = true
  scaleArgsOK : checkFragment referenceImages () 232 scaleArgs = true
  scaleCallOK : checkFragment referenceImages () 262 scaleCall = true
  advanceOK : checkFragment referenceImages () 266 advance = true
  linearArgsOK : checkFragment referenceImages () 274 linearArgs = true
  linearCallOK : checkFragment referenceImages () 326 linearCall = true
  leaveOK : checkFragment referenceImages () 330 leave = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

end Crypto.Kzg.ProofImpl.RISCV64
