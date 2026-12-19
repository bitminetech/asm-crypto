import Proofs.BlsPairingCheck.ARMTravel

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
open Crypto.BlsMillerLoop (Acc record)
open EthLib.Cryptography.Bls (Fp12)

theorem ChildEntry.mul_bounds (h : ChildEntry start l i k .mul s) :
    Grants ((BlsFp12MulStandard.ARM64.layout s).region .input) ((BlsFp12MulStandard.ARM64.layout s).region .result) (BlsFp12MulStandard.ARM64.frame s) (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) ∧
    Grants ((BlsFp12MulStandard.ARM64.layout s).region .other) ((BlsFp12MulStandard.ARM64.layout s).region .result) (BlsFp12MulStandard.ARM64.frame s) (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) := by
  have a : MulArgs l s := h.args
  rw [a.areas.1,a.areas.2.1,a.areas.2.2,mul_stack,h.stack]
  exact h.access.mul h.fits (by change 2992 ≤ 3760;decide)

theorem ChildEntry.mul_writes (h : ChildEntry start l i k .mul s) (base : Word) (p : Word)
    (hit : (BlsFp12MulStandard.ARM64.scope base s).exclusive p) : internal l (stack start).full p := by
  have a : MulArgs l s := h.args
  change ((BlsFp12MulStandard.ARM64.layout s).region .result).Contains p ∨ (BlsFp12MulStandard.ARM64.frame s).Contains p at hit
  rw [a.areas.2.2,mul_stack,h.stack] at hit
  exact hit.imp (h.access.frame.temp_in p)
    (Stack.child_in h.fits (by change 2992 ≤ 3760;decide) p)


theorem MulArgs.canonical_input {f : Fp12} (a : MulArgs l s) (h : Acc (memory s) l.work f) :
    ∀ j : Fin 2, (BlsFp12MulStandard.coefficients (BlsFp12MulStandard.ARM64.layout s) s.mem .input j).canonical := by
  rw [← a.left] at h
  exact h.canonical


theorem MulArgs.canonical_other {f : Fp12} (a : MulArgs l s) (h : Acc (memory s) l.queue f) :
    ∀ j : Fin 2, (BlsFp12MulStandard.coefficients (BlsFp12MulStandard.ARM64.layout s) s.mem .other j).canonical := by
  rw [← a.right] at h
  exact h.canonical

#print axioms ChildEntry.mul_bounds
#print axioms ChildEntry.mul_writes
#print axioms MulArgs.canonical_input
#print axioms MulArgs.canonical_other

end Crypto.BlsPairingCheck.ARM64
