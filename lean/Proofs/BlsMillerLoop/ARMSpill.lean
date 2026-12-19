import Proofs.BlsMillerLoop.ARMLoop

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

def spill (s : Arm64.State) := frameMem s 96#64
def pushed (s : Arm64.State) := runDecoded (saveCode 96#64) s
def install := [move .x19 .x0,move .x20 .x1,move .x21 .x2,move .x22 .x3]
def installed (s : Arm64.State) := runDecoded install s
def captured (s : Arm64.State) := runDecoded capture s

theorem capture_shape (s : Arm64.State) : captured s = restart (installed (pushed s)) := rfl

structure Pushed (s t : Arm64.State) : Prop where
  top : t.sp = (stack s).body
  mem : t.mem = spill s
  pc : t.pc = s.pc + 28#64
  args : buffers t = buffers s
  live : t.status = s.status
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  vregs : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  tpidrEl0 : t.tpidrEl0 = s.tpidrEl0

theorem push_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (frame : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Pushed s (pushed s) := by
  rw [pushed,enter_code s 96#64 aligned frame write]
  constructor <;> rfl

#print axioms capture_shape
#print axioms push_effect

end Crypto.BlsMillerLoop.ARM64
