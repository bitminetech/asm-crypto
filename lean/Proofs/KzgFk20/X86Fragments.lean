import Proofs.KzgFk20.X86Code
import Proofs.BlsG1Mul.X86StandardChildCalls
import Proofs.BlsG1Mul.X86StandardAmbient

namespace Crypto.Kzg.Fk20.X86_64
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
open Crypto.Kzg.Fk20.Image

set_option maxRecDepth 21000
set_option maxHeartbeats 45000000

def negateCount : Instr := ⟨.un .neg .q (.reg .rcx), 3⟩

def supported (i : Instr) : Bool :=
  operationChecked i.op ||
    decide (i = ⟨.shift .shl .q (.reg .rdx) (.imm8 11#8), 4⟩) ||
    decide (i = ⟨.shift .shl .q (.reg .rcx) (.imm8 6#8), 4⟩) ||
    decide (i = ⟨.shift .shl .q (.reg .rcx) (.imm8 5#8), 4⟩) ||
    decide (i = negateCount)

def checkFragment (adx : Bool) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt adx off = some i ∧ off + i.len ≤ byteLength (instructions adx) ∧ off < 2 ^ 64) &&
      supported i && (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment adx (off + i.len) tail

structure Fragments (adx : Bool) : Prop where
  setupOK : checkFragment adx 0 (setup adx) = true
  extendedCallOK : decodeAt adx 46 = some (callAt 46 (extendedDelta adx))
  shiftStartOK : checkFragment adx 51 shiftStart = true
  linearArgsOK : checkFragment adx 57 linearArgs = true
  linearCallOK : decodeAt adx 155 = some (callAt 155 (lincombDelta adx))
  linearNextOK : checkFragment adx 160 linearNext = true
  padStartOK : checkFragment adx 170 padStart = true
  padOK : checkFragment adx 176 pad = true
  padNextOK : checkFragment adx 352 padNext = true
  rootsArgsOK : checkFragment adx 369 (rootsArgs adx) = true
  rootsCallOK : decodeAt adx 387 = some (callAt 387 (rootsDelta adx))
  fftArgsOK : checkFragment adx 392 (fftArgs adx) = true
  fftCallOK : decodeAt adx 415 = some (callAt 415 (fftDelta adx))
  reversalArgsOK : checkFragment adx 420 (reversalArgs adx) = true
  reversalCallOK : decodeAt adx 442 = some (callAt 442 (reversalDelta adx))
  proofStartOK : checkFragment adx 447 proofStart = true
  compressArgsOK : checkFragment adx 450 compressArgs = true
  compressCallOK : decodeAt adx 472 = some (callAt 472 (compressDelta adx))
  compressNextOK : checkFragment adx 477 compressNext = true
  leaveOK : checkFragment adx 490 leave = true

theorem fragments (adx : Bool) : Fragments adx := by
  cases adx <;> constructor <;> decide +kernel

end Crypto.Kzg.Fk20.X86_64
