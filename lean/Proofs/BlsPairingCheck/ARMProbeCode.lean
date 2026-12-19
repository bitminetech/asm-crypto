import Proofs.BlsPairingCheck.ARMEnqueueRun
import Proofs.BlsPairingCheck.Probe

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

variable {q : Probe} {j : Nat} {a : Word}

def probeAt : Probe → Nat
  | .left => 228
  | .right => 280
  | .tail => 640

def readAt : Probe → Nat
  | .left => 236
  | .right => 288
  | .tail => 648

def compareAt : Probe → Nat
  | .left => 272
  | .right => 360
  | .tail => 1044

def probeCount : Probe → Nat
  | .left => 3
  | .right => 6
  | .tail => 33

def probeStart : Probe → List Arm64.Instr
  | .left => (zero 96 3).take 2
  | .right => (zero 336 6).take 2
  | .tail => (zero 624 33).take 2

def probeFinish : Probe → List Arm64.Instr
  | .left => [.addSubImm .W64 .SUBS .xzr .x9 0 false] ++ [.bCond .EQ 132]
  | .right => [.addSubImm .W64 .SUBS .xzr .x9 0 false] ++ [.bCond .EQ 44]
  | .tail => [.addSubImm .W64 .SUBS .xzr .x9 0 false]

def probeNext (q : Probe) (zero : Bool) : Nat :=
  match q with
  | .left => if zero then 408 else 280
  | .right => if zero then 408 else 368
  | .tail => 1048

def probeWords (n : Nat) := (List.replicate n testPair).flatten

theorem probe_succ (j : Nat) : probeWords (j+1) = probeWords j ++ testPair := by
  simp only [probeWords,List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,
    List.append_nil]

set_option maxHeartbeats 36000000 in
theorem probe_checked (q : Probe) :
    checkStraightLine program (probeAt q) (probeStart q) = true ∧
    checkStraightLine program (readAt q) (probeWords (probeCount q)) = true ∧
    checkStraightLine program (compareAt q) (probeFinish q) = true := by
  cases q <;> decide +kernel

#print axioms probe_succ
#print axioms probe_checked

end Crypto.BlsPairingCheck.ARM64
