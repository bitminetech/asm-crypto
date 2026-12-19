import Proofs.BlsPairingCheck.ARMTravel
import Proofs.BlsPairingCheck.ARMEndPair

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
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)

theorem ChildEntry.final_bounds (h : ChildEntry start l i k .final s) :
    Grants (BlsFp12Mul.whole (s.readReg64 .x0)) (BlsFp12Mul.whole (s.readReg64 .x2)) (BlsFinalExponentiation.ARM64.stack s) (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) ∧
    Grants (BlsFp12Mul.whole (s.readReg64 .x0)) (BlsFinalExponentiation.ARM64.buffers s 2888).work (BlsFinalExponentiation.ARM64.stack s) (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) := by
  have a : FinalArgs l s := h.args
  rw [a.input,a.output,a.buffers,final_stack,h.stack]
  exact h.access.final h.fits (le_refl _)

theorem ChildEntry.final_writes (h : ChildEntry start l i k .final s) (p : Word) (hit : (BlsFinalExponentiation.ARM64.parameters (finalBase start.pc) s 2888).exclusive p) :
    internal l (stack start).full p := by
  have a : FinalArgs l s := h.args
  change (BlsFinalExponentiation.ARM64.stack s).Contains p ∨ (BlsFp12Mul.whole (s.readReg64 .x2)).Contains p ∨ (BlsFinalExponentiation.ARM64.buffers s 2888).work.Contains p at hit
  rw [final_stack,h.stack,a.output,a.buffers] at hit
  rcases hit with stk|out|tmp
  · exact .inr (Stack.child_in h.fits (le_refl _) p stk)
  · exact .inl (h.access.frame.temp_in p out)
  · exact .inl (h.access.frame.exponent.inside p tmp)

theorem ChildEntry.final_access (h : ChildEntry start l i k .final s) (p : Word) (hit : (BlsFinalExponentiation.ARM64.parameters (finalBase start.pc) s 2888).exclusive p) :
    (fun p => s.mem.canRead p 1 = true) p ∧ (fun p => s.mem.canWrite p 1 = true) p :=
  ⟨h.access.reads p (.inr (.inr (h.final_writes p hit))),
   h.access.writes p (.inr (h.final_writes p hit))⟩

#print axioms ChildEntry.final_bounds
#print axioms ChildEntry.final_writes
#print axioms ChildEntry.final_access

end Crypto.BlsPairingCheck.ARM64
