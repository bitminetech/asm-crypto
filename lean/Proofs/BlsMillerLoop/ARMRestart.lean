import Proofs.BlsMillerLoop.ARMScanAll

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

def passStart (add : Bool) : Nat := if add then 536 else 448
def restart (s : Arm64.State) := runDecoded beginPass s
def restartEvents (s : Arm64.State) := decodedEvents beginPass s

theorem restart_checked (add : Bool) :
    checkStraightLine program (passStart add) beginPass = true := by
  cases add <;> decide +kernel

theorem restart_length (s : Arm64.State) : (restartEvents s).length = 2 := rfl

structure Restart (b : Buffers) (s t : Arm64.State) : Prop where
  regs : InPass s t
  row : OnRow b 0 t
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 8#64
  mem : t.mem = s.mem
  live : t.status = s.status

theorem restart_effect (a : Arguments b s) :
    Restart b s (restart s) := by
  obtain ⟨_,pairs,size⟩ := a
  refine ⟨?_,⟨?_,?_⟩,?_,?_,?_,?_⟩
  all_goals first | apply InPass.mk | skip
  all_goals simp (config := {decide := true}) [restart,remaining,beginPass,move,runDecoded,
    Arm64.execInstWithSvc,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,
    Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,
    Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,
    ← pairs,← size,Buffers.row,addr,BitVec.add_assoc]

#print axioms restart_checked
#print axioms restart_length
#print axioms restart_effect

end Crypto.BlsMillerLoop.ARM64
