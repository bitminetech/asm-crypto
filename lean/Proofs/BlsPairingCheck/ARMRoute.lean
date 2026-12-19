import Proofs.BlsPairingCheck.ARMCursor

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

inductive Route where
  | enqueue | consume | filled | drain | restart | initial

def Route.offset : Route → Nat
  | .enqueue => 404
  | .consume => 408
  | .filled => 420
  | .drain => 428
  | .restart => 508
  | .initial => 224

def Route.ops : Route → List Arm64.Instr
  | .enqueue => advance
  | .consume => bump ++ [.bCond .EQ 12]
  | .filled => full ++ [.bCond .NE (-196#64)]
  | .drain => [.cbz .W64 false .x24 88]
  | .restart => reset ++ [.cbz .W64 true .x22 (-284#64)]
  | .initial => [.cbz .W64 false .x22 292]

def Route.target : Route → Nat
  | .enqueue => 408
  | .consume => 428
  | .filled => 228
  | .drain => 516
  | .restart => 228
  | .initial => 516

def Route.trace (r : Route) (s : Arm64.State) : Trace := decodedEvents r.ops s

set_option maxHeartbeats 22000000 in
theorem Route.checked (r : Route) : checkStraightLine program r.offset r.ops = true := by
  cases r <;> decide +kernel

theorem Route.limit (r : Route) (s : Arm64.State) : (r.trace s).length ≤ 3 := by
  cases r
  · exact (by decide : 1 ≤ 3)
  · exact (by decide : 3 ≤ 3)
  · exact (by decide : 2 ≤ 3)
  · exact (by decide : 1 ≤ 3)
  · exact (by decide : 2 ≤ 3)
  · exact (by decide : 1 ≤ 3)

theorem Route.path (r : Route) (h : Active start l s)
    (pc : s.pc = start.pc + BitVec.ofNat 64 r.offset)
    (fixed : Preserved s (runDecoded r.ops s)) :
    Path start.pc s (r.trace s) (runDecoded r.ops s) :=
  fragment_exact (h.placed .wrapper) r.checked pc (fixed.live.trans h.live)

#print axioms Route.checked
#print axioms Route.limit
#print axioms Route.path

end Crypto.BlsPairingCheck.ARM64
