import Proofs.KzgFft.X86Code
import Proofs.BlsG1Mul.X86StandardChildCalls
import Proofs.BlsG1Mul.X86StandardAmbient

namespace Crypto.Kzg.Fft.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants localAccesses operationChecked operation_checked execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.PointMul.X86_64 (ParentForm observes)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt called call_effect observes_eq parentTrace)
open Crypto.Kzg.Fft.Image

set_option maxRecDepth 21000
set_option maxHeartbeats 45000000

def variableShift (i : Instr) :=
  match i.op with
  | .shift .shl .q (.reg _ false) .cl | .shift .shr .q (.reg _ false) .cl => true
  | _ => false

def supported (i : Instr) : Bool :=
  variableShift i || operationChecked i.op ||
    decide (i = ⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩) ||
    decide (i = ⟨.shift .shl .q (.reg .rdi) (.imm8 5#8), 4⟩) ||
    decide (i = ⟨.shift .shl .q (.reg .r9) (.imm8 5#8), 4⟩) ||
    decide (i = ⟨.shift .shl .q (.reg .r11) (.imm8 5#8), 4⟩)

def checkFragment (adx : Bool) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt adx off = some i ∧ off + i.len ≤ byteLength (instructions adx) ∧ off < 2 ^ 64) &&
      supported i && (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment adx (off + i.len) tail

structure Fragments (adx : Bool) : Prop where
  setupOK : checkFragment adx 0 (setup adx) = true
  reversalCallOK : decodeAt adx 33 = some (callAt 33 (reversalDelta adx))
  startOK : checkFragment adx 38 start = true
  stageGuardOK : checkFragment adx 47 stageGuard = true
  resetOK : checkFragment adx 56 reset = true
  indicesOK : checkFragment adx 65 indices = true
  directionOK : checkFragment adx 139 direction = true
  invertIndexOK : checkFragment adx 144 invertIndex = true
  productArgsOK : checkFragment adx 157 productArgs = true
  productCallOK : decodeAt adx 174 = some (callAt 174 (mulDelta adx))
  diffArgsOK : checkFragment adx 179 diffArgs = true
  diffCallOK : decodeAt adx 193 = some (callAt 193 (subDelta adx))
  sumArgsOK : checkFragment adx 198 sumArgs = true
  sumCallOK : decodeAt adx 212 = some (callAt 212 (addDelta adx))
  copyOK : checkFragment adx 217 copy = true
  pairNextOK : checkFragment adx 257 pairNext = true
  stageNextOK : checkFragment adx 286 stageNext = true
  inverseGuardOK : checkFragment adx 298 inverseGuard = true
  halfWriteOK : checkFragment adx 307 halfWrite = true
  doubleArgsOK : checkFragment adx 344 doubleArgs = true
  doubleCallOK : decodeAt adx 357 = some (callAt 357 (addDelta adx))
  scaleStartOK : checkFragment adx 362 scaleStart = true
  scaleArgsOK : checkFragment adx 365 scaleArgs = true
  scaleCallOK : decodeAt adx 384 = some (callAt 384 (mulDelta adx))
  scaleCopyOK : checkFragment adx 389 scaleCopy = true
  scaleNextOK : checkFragment adx 433 scaleNext = true
  leaveOK : checkFragment adx 442 leave = true

theorem fragments (adx : Bool) : Fragments adx := by
  cases adx <;> constructor <;> decide +kernel

end Crypto.Kzg.Fft.X86_64
