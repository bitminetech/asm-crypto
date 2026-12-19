import Proofs.BlsMillerLoop.X86Capture
import Proofs.BlsMillerLoop.SavedArea

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.X86_64 (byteView_write64)
open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller caller_enter_execution entered_caller_state)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

open Crypto.ARM64.Imported (caller_outside_delta)

open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_outside)
open Crypto.X86_64 (byteView)

theorem Captured.counter (h : Captured s t) (fit : (stack s).fits) :
    CounterWrite (stack s) (byteView (spill s)) (memory t) := by
  intro p away
  rw [memory,h.mem,byteView_write64]
  apply write64_cells_outside
  exact caller_outside_delta _ (Stack.counter_valid fit (by decide : 8 ≤ 56)) p away

theorem Captured.localWrite (h : Captured s t) (fit : (stack s).fits) :
    LocalWrite (stack s) (memory s) (memory t) := by
  intro p away
  have own : (stack s).link ≤ (stack s).own := by exact (by decide : 8 ≤ 56)
  have no : ¬(stack s).counterArea.Contains p := by
    change ¬((stack s).body.toNat ≤ p.toNat ∧ p.toNat < (stack s).body.toNat + 8)
    change ¬((stack s).body.toNat ≤ p.toNat ∧ p.toNat < (stack s).body.toNat + 56) at away
    omega
  have noSave : ¬(stack s).savedArea.Contains p := fun hit => away (Stack.save_in fit own p hit)
  rw [h.counter fit p no]
  have far : 48 ≤ (p - savedBase s).toNat :=
    caller_outside_delta _ (Stack.save_valid fit own) p noSave
  have same : (spill s).read p = s.mem.read p := by
    rw [spill,← frame_saved_memory .entry]
    exact frame_saved_outside .entry s p far
  simp only [memory,byteView,Arm64.Memory.ofFn,same]

theorem Captured.saved (h : Captured s t) (fit : (stack s).fits)
    (hist : PassFrame b (stack s) (memory t) n) :
    Unchanged (byteView (spill s)) n (stack s).savedArea := by
  have own : (stack s).link ≤ (stack s).own := by change 8 ≤ 56;decide
  have kept := hist.preservesSaved fit own
  intro p hit
  exact (kept p hit).trans (h.counter fit p (fun c => Stack.save_apart fit own p ⟨c,hit⟩))

#print axioms Captured.counter
#print axioms Captured.localWrite
#print axioms Captured.saved

end Crypto.BlsMillerLoop.X86_64
