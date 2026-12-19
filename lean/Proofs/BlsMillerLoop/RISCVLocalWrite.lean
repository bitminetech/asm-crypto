import Proofs.BlsMillerLoop.RISCVCapture
import Proofs.BlsMillerLoop.SavedArea

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)
open EthLib.Cryptography.Bls (Fp12)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)

open Crypto.ARM64.Imported (caller_outside_delta)

theorem Captured.localWrite (h : Captured s t) (fit : (stack s).fits) :
    LocalWrite (stack s) (memory s) (memory t) := by
  intro p away
  rw [memory,h.mem]
  apply Crypto.HMACSHA256.ARM64.writeWords_outside
  have far := caller_outside_delta _ (Stack.local_valid fit) p away
  exact Nat.le_trans (by decide : 8 * 13 ≤ 112) far

theorem Captured.saved (h : Captured s t) (fit : (stack s).fits)
    (hist : PassFrame b (stack s) (memory t) n) :
    Unchanged (spill s) n (stack s).savedArea := by
  have own : (stack s).link ≤ (stack s).own := by change 0 ≤ 112;decide
  have kept := hist.preservesSaved fit own
  rw [memory,h.mem] at kept
  exact kept

#print axioms Captured.localWrite
#print axioms Captured.saved

end Crypto.BlsMillerLoop.RISCV64
