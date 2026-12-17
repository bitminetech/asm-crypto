import Proofs.KzgG1Lincomb.X86Code
import Proofs.BlsG1Mul.X86StandardChildCalls
import Proofs.BlsG1Mul.X86StandardAmbient

namespace Crypto.Kzg.G1Lincomb.X86_64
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
open Crypto.Kzg.G1Lincomb.Image

set_option maxRecDepth 21000
set_option maxHeartbeats 45000000

def supported (i : Instr) : Bool :=
  operationChecked i.op ||
    decide (i = ⟨.shift .shl .q (.reg .r9) (.imm8 5#8), 4⟩)

def checkFragment (adx : Bool) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt adx off = some i ∧ off + i.len ≤ byteLength (instructions adx) ∧ off < 2 ^ 64) &&
      supported i && (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment adx (off + i.len) tail

structure Fragments (adx : Bool) : Prop where
  setupOK : checkFragment adx 0 (setup adx) = true
  initStartOK : checkFragment adx 63 initStart = true
  initWordOK : checkFragment adx 77 initWord = true
  initGuardOK : checkFragment adx 98 initGuard = true
  convertStartOK : checkFragment adx 107 convertStart = true
  convertArgsOK : checkFragment adx 110 convertArgs = true
  canonicalCallOK : decodeAt adx 129 = some (callAt 129 (canonicalDelta adx))
  convertNextOK : checkFragment adx 134 convertNext = true
  scanStartOK : checkFragment adx 143 scanStart = true
  scanWindowOK : checkFragment adx 149 scanWindow = true
  scanDigitOK : checkFragment adx 156 scanDigit = true
  scanNextOK : checkFragment adx 176 scanNext = true
  scanMoreOK : checkFragment adx 185 scanMore = true
  scanEndOK : checkFragment adx 190 scanEnd = true
  clearStartOK : checkFragment adx 195 clearStart = true
  clearArgsOK : checkFragment adx 213 clearArgs = true
  clearWordOK : checkFragment adx 228 clearWord = true
  clearNextOK : checkFragment adx 249 clearNext = true
  bucketStartOK : checkFragment adx 262 bucketStart = true
  bucketDigitOK : checkFragment adx 265 bucketDigit = true
  bucketArgsOK : checkFragment adx 290 bucketArgs = true
  bucketCallOK : decodeAt adx 317 = some (callAt 317 (addDelta adx))
  bucketCopyOK : checkFragment adx 322 bucketCopy = true
  bucketWordOK : checkFragment adx 330 bucketWord = true
  bucketNextOK : checkFragment adx 351 bucketNext = true
  runningStartOK : checkFragment adx 360 runningStart = true
  runningArgsOK : checkFragment adx 366 runningArgs = true
  runningCallOK : decodeAt adx 393 = some (callAt 393 (addDelta adx))
  runningCopyOK : checkFragment adx 398 runningCopy = true
  runningWordOK : checkFragment adx 406 runningWord = true
  partialArgsOK : checkFragment adx 427 partialArgs = true
  partialCallOK : decodeAt adx 449 = some (callAt 449 (addDelta adx))
  partialCopyOK : checkFragment adx 454 partialCopy = true
  partialWordOK : checkFragment adx 462 partialWord = true
  runningNextOK : checkFragment adx 483 runningNext = true
  totalArgsOK : checkFragment adx 489 totalArgs = true
  totalCallOK : decodeAt adx 507 = some (callAt 507 (addDelta adx))
  totalCopyOK : checkFragment adx 512 totalCopy = true
  totalWordOK : checkFragment adx 520 totalWord = true
  totalGuardOK : checkFragment adx 541 totalGuard = true
  twiceStartOK : checkFragment adx 551 twiceStart = true
  twiceArgsOK : checkFragment adx 557 twiceArgs = true
  twiceCallOK : decodeAt adx 571 = some (callAt 571 (addDelta adx))
  twiceCopyOK : checkFragment adx 576 twiceCopy = true
  twiceWordOK : checkFragment adx 584 twiceWord = true
  twiceNextOK : checkFragment adx 605 twiceNext = true
  restartOK : checkFragment adx 611 restart = true
  successOK : checkFragment adx 625 success = true
  leaveOK : checkFragment adx 627 leave = true

theorem fragments (adx : Bool) : Fragments adx := by
  cases adx <;> constructor <;> decide +kernel

end Crypto.Kzg.G1Lincomb.X86_64
