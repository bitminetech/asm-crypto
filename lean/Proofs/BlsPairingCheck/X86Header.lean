import Proofs.BlsPairingCheck.X86Length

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
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations observed Grants)

open Crypto.ARM64.Imported (caller_region_write)

def lengthEvents (s : X86.Cpu) : Trace := observations lengthCode s

theorem Active.header {answer : Bool} {f : Fp12} (h : Active start auth l s)
    (v : Travel start l s) (pc : s.rip = start.rip + 909#64) (ptr : Pointers l i 0 0 s)
    (scan : Scan l answer [] (memory s) f []) :
    let t := execute lengthCode s
    Motion start auth l s (lengthEvents s) t ∧ Before start auth l i 0 0 .final t ∧ LastInput l answer f t := by
  have win := h.access.frame.length_word
  have write := fun p hit => h.access.writes p (.inr (.inl (win.inside p hit)))
  have grants : Crypto.BlsFp12CyclotomicPow.X86_64.Grants auth lengthCode s := by
    refine ⟨⟨[⟨true,l.queue,8⟩],?_,?_⟩,trivial⟩
    · simp [observed,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        fromReg,Ea.addr,Ea.offset,ptr.work,Layout.queue]
    · intro a hit p incl
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨j,fit,rfl⟩ := incl
      exact write _ (caller_region_contains_offset _ win.valid j fit)
  have eff := length_effect ptr h.live
  have run : Path start auth s (lengthEvents s) (execute lengthCode s) :=
    .wrapper (scalar_observations length_checked pc grants (eff.1.live.trans h.live) h.placed)
  have imp := stored_impact h.access.frame h.fits win eff.2.2.1
  have step : Motion start auth l s (lengthEvents s) (execute lengthCode s) :=
    ⟨run,h.advance run eff.1 imp.keeps,eff.1,imp⟩
  have last := scan.header h.access.frame eff.2.2.1
  refine ⟨step,⟨step.active,step.travel v,?_,eff.2.2.2⟩,last.1,last.2⟩
  rw [eff.2.1,pc,BitVec.add_assoc]
  rfl

#print axioms Active.header

end Crypto.BlsPairingCheck.X86_64
