import Proofs.BlsFastAggregateVerifyCached.ARMCapture
import Proofs.AES128CTR.ARM64Registers
import Proofs.BlsG2Neg.ARM64Trace

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation address_delta dataAccesses instructionObservation
  loaded_fetch_of_fetch runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm call_state checkStraightLine_permitted fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.Baseline (Address)

inductive Image where
  | wrapper

def imageAt (base : Address) : Image → Arm64.Program
  | .wrapper => Crypto.Poly1305.ARM64.routineImage arm64Instructions base

def program := Crypto.Poly1305.ARM64.routineImage arm64Instructions

theorem capture_checked :
    Crypto.Poly1305.ARM64.checkStraightLine program 0 entryCode = true := by decide +kernel

#print axioms capture_checked

end Crypto.BlsFastAggregateVerifyCached.ARM64
