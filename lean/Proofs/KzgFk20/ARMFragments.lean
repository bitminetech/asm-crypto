import Proofs.KzgFk20.ARMCode
import Proofs.KzgBatchInverse.ARMLinked

namespace Crypto.Kzg.Fk20.ARM64
open Arm64 (Instr)
open Crypto.Kzg.Fk20.Image
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
set_option maxRecDepth 21000
set_option maxHeartbeats 16000000

def wrapper := routineImage arm64Instructions
def callAt (off : Nat) (delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta - off))

structure Fragments : Prop where
  setupOK : checkStraightLine wrapper 0 setup = true
  extendedCallOK : decodeAt 64 = some (callAt 64 (arm64ExtendedDelta))
  shiftStartOK : checkStraightLine wrapper 68 shiftStart = true
  linearArgsOK : checkStraightLine wrapper 80 linearArgs = true
  linearCallOK : decodeAt 152 = some (callAt 152 (arm64LincombDelta))
  linearNextOK : checkStraightLine wrapper 156 linearNext = true
  padStartOK : checkStraightLine wrapper 168 padStart = true
  padOK : checkStraightLine wrapper 172 pad = true
  padNextOK : checkStraightLine wrapper 268 padNext = true
  rootsArgsOK : checkStraightLine wrapper 280 rootsArgs = true
  rootsCallOK : decodeAt 296 = some (callAt 296 (arm64RootsDelta))
  fftArgsOK : checkStraightLine wrapper 300 fftArgs = true
  fftCallOK : decodeAt 316 = some (callAt 316 (arm64FftDelta))
  reversalArgsOK : checkStraightLine wrapper 320 reversalArgs = true
  reversalCallOK : decodeAt 332 = some (callAt 332 (arm64ReversalDelta))
  proofStartOK : checkStraightLine wrapper 336 proofStart = true
  compressArgsOK : checkStraightLine wrapper 340 compressArgs = true
  compressCallOK : decodeAt 356 = some (callAt 356 (arm64CompressDelta))
  compressNextOK : checkStraightLine wrapper 360 compressNext = true
  leaveOK : checkStraightLine wrapper 372 leave = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

end Crypto.Kzg.Fk20.ARM64
