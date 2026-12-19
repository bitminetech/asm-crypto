import Proofs.BlsPairingCheck.RISCVEnqueueRun
import Proofs.BlsPairingCheck.Probe

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

variable {q : Probe} {j : Nat} {a : Word}

def probeAt : Probe → Nat
  | .left => 104
  | .right => 132
  | .tail => 374

def readAt : Probe → Nat
  | .left => 112
  | .right => 140
  | .tail => 384

def compareAt : Probe → Nat
  | .left => 128
  | .right => 156
  | .tail => 400

def probeCount : Probe → Nat
  | .left => 6
  | .right => 12
  | .tail => 66

def probeStart : Probe → List Op
  | .left => (zero 21 96 6 2).take 3
  | .right => (zero 21 336 12 2).take 3
  | .tail => (zero 18 624 66 4).take 3

def probeFinish : Probe → List Op
  | .left => [] ++ [scalar (.branch .eq 5 0 68) 4]
  | .right => [] ++ [scalar (.branch .eq 5 0 40) 4]
  | .tail => []

def probeNext (q : Probe) (zero : Bool) : Nat :=
  match q with
  | .left => if zero then 196 else 132
  | .right => if zero then 196 else 160
  | .tail => 400

set_option maxHeartbeats 36000000 in
theorem probe_checked (q : Probe) :
    checkFragment Image.riscvInstructions (probeAt q) (probeStart q) = true ∧
    checkFragment Image.riscvInstructions (readAt q) testWord = true ∧
    checkFragment Image.riscvInstructions (compareAt q) (probeFinish q) = true := by
  cases q <;> decide +kernel

#print axioms probe_checked

end Crypto.BlsPairingCheck.RISCV64
