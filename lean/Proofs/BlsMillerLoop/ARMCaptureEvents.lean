import Proofs.BlsMillerLoop.ARMStackGrants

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

def captureEvents (s : Arm64.State) := decodedEvents capture s

theorem capture_checked : checkStraightLine program 0 capture = true := by
  decide +kernel

theorem capture_size (s : Arm64.State) : (captureEvents s).length = 13 := rfl

open Crypto.HMACSHA256.ARM64 (decodedEvents_append save_code_events frameEnterEvents)

theorem install_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (install ++ beginPass) s = decodedEvents (install ++ beginPass) t := by
  simp (config := {decide := true}) [install,beginPass,move,decodedEvents,instructionObservation,
    Crypto.ARM64.Imported.dataAccesses,Arm64.execInstWithSvc,Arm64.execLogicalShift,
    Arm64.evalLogical,Arm64.State.writeReg,Arm64.State.writeReg64,Arm64.State.advancePC,pc,sp]

theorem capture_public (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (aligned : s.spAligned = true) (frame : (s.sp - 96#64) &&& 15#64 = 0#64)
    (sw : Writes s) (tw : Writes t) : captureEvents s = captureEvents t := by
  have aligned' : t.spAligned = true := by simpa [Arm64.State.spAligned,sp] using aligned
  have frame' : (t.sp - 96#64) &&& 15#64 = 0#64 := by rw [← sp];exact frame
  have p := push_effect s aligned frame sw
  have q := push_effect t aligned' frame' tw
  have same : (pushed s).pc = (pushed t).pc := by rw [p.pc,q.pc,pc]
  have stackEq : (pushed s).sp = (pushed t).sp := by rw [p.top,q.top];simp [Stack.body,stack,sp]
  change decodedEvents (saveCode 96#64 ++ install ++ beginPass) s =
    decodedEvents (saveCode 96#64 ++ install ++ beginPass) t
  rw [List.append_assoc,decodedEvents_append,decodedEvents_append _ _ t,
    save_code_events s _ aligned frame sw,save_code_events t _ aligned' frame' tw,pc,sp]
  exact congrArg (List.append _) (install_public same stackEq)

#print axioms capture_checked
#print axioms capture_size
#print axioms install_public
#print axioms capture_public

end Crypto.BlsMillerLoop.ARM64
