import Proofs.BlsPairingCheck.X86ProbeEffect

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
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)

def Readable (auth : Authority) (q : Probe) (l : Layout) (i : Nat) (_s : X86.Cpu) : Prop :=
  ∀ j < q.words, (⟨word (q.base l i) j,8⟩ : Region).Valid ∧ ∀ p, (⟨word (q.base l i) j,8⟩ : Region).Contains p → CanRead auth p

structure TestReady (auth : Authority) (s : X86.Cpu) : Prop where
  grants : Crypto.BlsFp12CyclotomicPow.X86_64.Grants auth testWord s
  live : s.ms = none

omit [FeatureProfile] in
theorem Readable.keep (h : Readable auth q l i s) (_same : memory t = memory s) : Readable auth q l i t := by
  exact h

theorem Active.readable (h : Active start auth l s) (allowed : q.allowed l i) : Readable auth q l i s := by
  intro j hj
  have w := (h.access.frame.probe allowed).at_word hj
  have ok := fun p hit => h.access.reads p (w.inside p hit)
  exact ⟨w.valid,ok⟩

omit [FeatureProfile] in
theorem Reading.ready (p : Reading q l i j s) (h : Readable auth q l i s)
    (fit : j + 1 ≤ q.words) (live : s.ms = none) : TestReady auth s := by
  refine ⟨⟨⟨[⟨false,s.regs.get .rcx,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,trivial⟩,live⟩
  · simp [observed,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset]
  · intro z member r hit
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨m,hm,rfl⟩ := hit
    have small : j < q.words := fit
    have v : (⟨word (q.base l i) j,8⟩ : Region).Contains (word (q.base l i) j + BitVec.ofNat 64 m) := by
      exact caller_region_contains_offset _ (h j small).1 m hm
    rw [p.addr]
    exact (h j small).2 _ v

theorem TestReady.effect (h : TestReady auth s) (p : Pointers l i n k s) :
    ReadResult l i n k s (execute testWord s) :=
  test_effect p h.live

#print axioms Readable.keep
#print axioms Active.readable
#print axioms Reading.ready
#print axioms TestReady.effect

end Crypto.BlsPairingCheck.X86_64
