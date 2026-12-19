import Proofs.BlsPairingCheck.X86Travel

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
open Crypto.BlsMillerLoop (Acc record)
open EthLib.Cryptography.Bls (Fp12)

theorem ChildEntry.mul_bounds (h : ChildEntry start auth l i k .mul s) :
    Grants (BlsFp12MulStandard.X86_64.inputArea s) (BlsFp12MulStandard.X86_64.outputArea s) (BlsFp12MulStandard.X86_64.frame s) (CanRead auth) (CanWrite auth) ∧
    Grants (BlsFp12MulStandard.X86_64.otherArea s) (BlsFp12MulStandard.X86_64.outputArea s) (BlsFp12MulStandard.X86_64.frame s) (CanRead auth) (CanWrite auth) := by
  have a : MulArgs l s := h.args
  rw [a.areas.1,a.areas.2.1,a.areas.2.2,mul_stack,h.stack]
  exact h.access.mul h.fits (by change 2920 ≤ 3624;decide)

theorem ChildEntry.mul_writes (h : ChildEntry start auth l i k .mul s) (p : Word)
    (hit : (BlsFp12MulStandard.X86_64.scope s).exclusive p) : internal l (stack start).full p := by
  have a : MulArgs l s := h.args
  change (BlsFp12MulStandard.X86_64.outputArea s).Contains p ∨ (BlsFp12MulStandard.X86_64.frame s).Contains p at hit
  rw [a.areas.2.2,mul_stack,h.stack] at hit
  exact hit.imp (h.access.frame.temp_in p)
    (Stack.child_in h.fits (by change 2920 ≤ 3624;decide) p)

omit [FeatureProfile] in
theorem MulArgs.canonical_input {f : Fp12} (a : MulArgs l s) (h : Acc (memory s) l.work f) :
    ∀ j : Fin 2, (BlsFp12MulStandard.coefficients (BlsFp12MulStandard.X86_64.layout s) (Crypto.X86_64.byteView s.mem) .input j).canonical := by
  rw [← a.left] at h
  exact h.canonical

omit [FeatureProfile] in
theorem MulArgs.canonical_other {f : Fp12} (a : MulArgs l s) (h : Acc (memory s) l.queue f) :
    ∀ j : Fin 2, (BlsFp12MulStandard.coefficients (BlsFp12MulStandard.X86_64.layout s) (Crypto.X86_64.byteView s.mem) .other j).canonical := by
  rw [← a.right] at h
  exact h.canonical

#print axioms ChildEntry.mul_bounds
#print axioms ChildEntry.mul_writes
#print axioms MulArgs.canonical_input
#print axioms MulArgs.canonical_other

end Crypto.BlsPairingCheck.X86_64
