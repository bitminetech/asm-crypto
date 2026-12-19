import Proofs.BlsPairingCheck.X86Travel
import Proofs.BlsPairingCheck.X86EndPair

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
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)

theorem ChildEntry.final_bounds (h : ChildEntry start auth l i k .final s) :
    Grants (BlsFp12Mul.whole (s.regs.get .rdi)) (BlsFp12Mul.whole (s.regs.get .rdx)) (BlsFinalExponentiation.X86_64.stack s) (CanRead auth) (CanWrite auth) ∧
    Grants (BlsFp12Mul.whole (s.regs.get .rdi)) (BlsFinalExponentiation.X86_64.buffers s 2888).work (BlsFinalExponentiation.X86_64.stack s) (CanRead auth) (CanWrite auth) := by
  have a : FinalArgs l s := h.args
  rw [a.input,a.output,a.buffers,final_stack,h.stack]
  exact h.access.final h.fits (le_refl _)

theorem ChildEntry.final_writes (h : ChildEntry start auth l i k .final s) (p : Word) (hit : (BlsFinalExponentiation.X86_64.parameters s 2888).exclusive p) :
    internal l (stack start).full p := by
  have a : FinalArgs l s := h.args
  change (BlsFinalExponentiation.X86_64.stack s).Contains p ∨ (BlsFp12Mul.whole (s.regs.get .rdx)).Contains p ∨ (BlsFinalExponentiation.X86_64.buffers s 2888).work.Contains p at hit
  rw [final_stack,h.stack,a.output,a.buffers] at hit
  rcases hit with stk|out|tmp
  · exact .inr (Stack.child_in h.fits (le_refl _) p stk)
  · exact .inl (h.access.frame.temp_in p out)
  · exact .inl (h.access.frame.exponent.inside p tmp)

theorem ChildEntry.final_access (h : ChildEntry start auth l i k .final s) (p : Word) (hit : (BlsFinalExponentiation.X86_64.parameters s 2888).exclusive p) :
    (CanRead auth) p ∧ (CanWrite auth) p :=
  ⟨h.access.reads p (.inr (.inr (h.final_writes p hit))),
   h.access.writes p (.inr (h.final_writes p hit))⟩

theorem ChildEntry.final_link (h : ChildEntry start auth l i k .final s) :
    BlsFinalExponentiation.X86_64.returnSlot s = (stack start).returnSlot := by
  rw [BlsFinalExponentiation.X86_64.returnSlot,h.stack]
  rfl

theorem ChildEntry.final_separate (h : ChildEntry start auth l i k .final s)
    (p : Word) (hit : (BlsFinalExponentiation.X86_64.parameters s 2888).exclusive p) :
    ¬(BlsFinalExponentiation.X86_64.returnSlot s).Contains p ∧
    ¬(BlsFp12Mul.whole (s.regs.get .rdi)).Contains p := by
  obtain ⟨a,b⟩ := h.final_bounds
  constructor
  · intro link
    rw [h.final_link] at link
    rcases hit with stk|out|tmp
    · rw [final_stack,h.stack] at stk
      exact Stack.child_link h.fits (le_refl _) p ⟨stk,link⟩
    · have args : FinalArgs l s := h.args
      change (record (s.regs.get .rdx)).Contains p at out
      rw [args.output] at out
      exact h.access.frame.scratchStack p ⟨Stack.link_in h.fits p link,h.access.frame.temp_in p out⟩
    · have args : FinalArgs l s := h.args
      rw [args.buffers] at tmp
      exact h.access.frame.scratchStack p ⟨Stack.link_in h.fits p link,h.access.frame.exponent.inside p tmp⟩
  · intro src
    rcases hit with stk|out|tmp
    · exact a.inputStack p ⟨src,stk⟩
    · exact a.separate p ⟨src,out⟩
    · exact b.separate p ⟨src,tmp⟩

#print axioms ChildEntry.final_bounds
#print axioms ChildEntry.final_writes
#print axioms ChildEntry.final_access
#print axioms ChildEntry.final_link
#print axioms ChildEntry.final_separate

end Crypto.BlsPairingCheck.X86_64
