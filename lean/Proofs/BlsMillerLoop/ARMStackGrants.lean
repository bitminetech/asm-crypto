import Proofs.BlsMillerLoop.ARMLocalWrite
import Proofs.HMACSHA256.ARM64FrameTrace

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

open Crypto.BlsMiller (word_reads word_writes)

def Writes (s : Arm64.State) := ∀ i : Fin 12,
  s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

def Reads (s : Arm64.State) := ∀ i : Fin 12,
  s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem capture_grants (fit : (stack s).fits)
    (access : Access (buffers s) (stack s).full (fun p => s.mem.canRead p 1 = true)
      (fun p => s.mem.canWrite p 1 = true)) : Writes s :=
  word_writes (m := s.mem) (n := 12) (Stack.local_valid fit)
    (fun p hit => access.writes p (.inr (.inr (.inl (Stack.local_in fit p hit))))) (Nat.le_refl 96)

theorem release_grants (h : Active base b (stack s) t) : Reads t := by
  intro i
  rw [h.top]
  exact word_reads (m := t.mem) (n := 12) (Stack.local_valid h.fits)
    (fun p hit => h.access.reads p (.inr (.inr (.inr (Stack.local_in h.fits p hit))))) (Nat.le_refl 96) i

#print axioms capture_grants
#print axioms release_grants

end Crypto.BlsMillerLoop.ARM64
