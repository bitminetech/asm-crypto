import Proofs.BlsPairingCheck.RISCVCursor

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

inductive Route where
  | enqueue | consume | filled | drain | restart | initial | vacant

def Route.offset : Route → Nat
  | .enqueue => 194
  | .consume => 196
  | .filled => 206
  | .drain => 212
  | .restart => 292
  | .initial => 98
  | .vacant => 102

def Route.ops : Route → List Op
  | .enqueue => advance
  | .consume => bump ++ [scalar (.branch .eq 20 0 10) 4]
  | .filled => full
  | .drain => [scalar (.branch .eq 22 0 86) 4]
  | .restart => reset ++ [scalar (.branch .ne 20 0 (-190#64)) 4]
  | .initial => [scalar (.branch .ne 20 0 6) 4]
  | .vacant => [scalar (.jump 196) 2]

def Route.target : Route → Nat
  | .enqueue => 196
  | .consume => 212
  | .filled => 104
  | .drain => 298
  | .restart => 104
  | .initial => 104
  | .vacant => 298

def Route.trace (r : Route) (s : Crypto.RISCV64.CPU) : Trace := nativeEvents (observations r.ops s)

set_option maxHeartbeats 22000000 in
theorem Route.checked (r : Route) : checkFragment Image.riscvInstructions r.offset r.ops = true := by
  cases r <;> decide +kernel

theorem Route.limit (r : Route) (s : Crypto.RISCV64.CPU) : (r.trace s).length ≤ 3 := by
  cases r
  · exact (by decide : 1 ≤ 3)
  · exact (by decide : 3 ≤ 3)
  · exact (by decide : 2 ≤ 3)
  · exact (by decide : 1 ≤ 3)
  · exact (by decide : 2 ≤ 3)
  · exact (by decide : 1 ≤ 3)
  · exact (by decide : 1 ≤ 3)

theorem Route.grants (r : Route) (s : CPU) : DataGrants r.ops s := by
  cases r <;> repeat' first | exact trivial | exact rfl | constructor

theorem Route.path (r : Route) (h : Active start sc l s)
    (pc : s.pc = start.pc + BitVec.ofNat 64 r.offset)
    (_fixed : Preserved s (runDecoded r.ops s)) :
    Path start sc s (r.trace s) (runDecoded r.ops s) :=
  fragment_exact h.placed h.perm r.checked pc (r.grants s)

#print axioms Route.checked
#print axioms Route.limit
#print axioms Route.grants
#print axioms Route.path

end Crypto.BlsPairingCheck.RISCV64
