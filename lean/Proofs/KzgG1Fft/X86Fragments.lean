import Proofs.KzgG1Fft.X86Code
import Proofs.BlsG1Mul.X86StandardChildCalls
import Proofs.BlsG1Mul.X86StandardAmbient

namespace Crypto.Kzg.G1Fft.X86_64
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
open Crypto.Kzg.G1Fft.Image

set_option maxRecDepth 21000
set_option maxHeartbeats 45000000

def supported (i : Instr) : Bool :=
  operationChecked i.op ||
    decide (i = ⟨.shift .shl .q (.reg .rdi) (.imm8 5#8), 4⟩)

def checkFragment (adx : Bool) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt adx off = some i ∧ off + i.len ≤ byteLength (instructions adx) ∧ off < 2 ^ 64) &&
      supported i && (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment adx (off + i.len) tail

structure Fragments (adx : Bool) : Prop where
  setupOK : checkFragment adx 0 (setup adx) = true
  reversalCallOK : decodeAt adx 33 = some (callAt 33 (reversalDelta adx))
  startOK : checkFragment adx 38 start = true
  stageGuardOK : checkFragment adx 50 stageGuard = true
  resetOK : checkFragment adx 59 reset = true
  indicesOK : checkFragment adx 62 indices = true
  canonicalCallOK : decodeAt adx 131 = some (callAt 131 (canonicalDelta adx))
  productArgsOK : checkFragment adx 136 productArgs = true
  productCallOK : decodeAt adx 154 = some (callAt 154 (mulDelta adx))
  negArgsOK : checkFragment adx 159 negArgs = true
  negCallOK : decodeAt adx 172 = some (callAt 172 (negDelta adx))
  diffArgsOK : checkFragment adx 177 diffArgs = true
  diffCallOK : decodeAt adx 194 = some (callAt 194 (addDelta adx))
  sumArgsOK : checkFragment adx 199 sumArgs = true
  sumCallOK : decodeAt adx 216 = some (callAt 216 (addDelta adx))
  copyStartOK : checkFragment adx 221 copyStart = true
  copyOK : checkFragment adx 227 copy = true
  pairNextOK : checkFragment adx 252 pairNext = true
  stageNextOK : checkFragment adx 265 stageNext = true
  leaveOK : checkFragment adx 276 leave = true

theorem fragments (adx : Bool) : Fragments adx := by
  cases adx <;> constructor <;> decide +kernel

end Crypto.Kzg.G1Fft.X86_64
