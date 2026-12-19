import Proofs.BlsMillerLoop.ARMCapture
import Proofs.BlsMillerLoop.SavedArea

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
open EthLib.Cryptography.Bls (Fp12)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code savedRegister restoreCode)

open Crypto.ARM64.Imported (caller_outside_delta)

theorem Captured.localWrite (h : Captured s t) (fit : (stack s).fits) :
    LocalWrite (stack s) (memory s) (memory t) := by
  intro p away
  rw [memory,h.mem]
  apply Crypto.HMACSHA256.ARM64.writeWords_outside
  have far := caller_outside_delta _ (Stack.local_valid fit) p away
  exact far

theorem Captured.saved (h : Captured s t) (fit : (stack s).fits)
    (hist : PassFrame b (stack s) (memory t) n) :
    Unchanged (spill s) n (stack s).savedArea := by
  have own : (stack s).link ≤ (stack s).own := by change 0 ≤ 96;decide
  have kept := hist.preservesSaved fit own
  rw [memory,h.mem] at kept
  exact kept

#print axioms Captured.localWrite
#print axioms Captured.saved

end Crypto.BlsMillerLoop.ARM64
