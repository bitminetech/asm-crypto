import Proofs.BlsPairingCheck.X86ProbeFlag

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
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations_append)
open Crypto.BlsMillerLoop.X86_64 (joined)


variable {hit : Bool}

theorem Cursor.end_read (h : Cursor start auth l (compareAt q) i n k s) (v : (s.regs.get .rax == 0#64) = hit) :
    let t := execute (probeFinish q) s
    Across start auth l i n k (probeNext q hit) s (endEvents q s) t ∧ zeroFlag t = hit := by
  obtain ⟨eff,flag⟩ := h.decide_probe v
  have grants : Crypto.BlsFp12CyclotomicPow.X86_64.Grants auth (probeFinish q) s := by
    cases q
    · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
    · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
    · exact ⟨⟨[],rfl,by simp⟩,trivial⟩
  have run : Path start auth s (endEvents q s) (execute (probeFinish q) s) :=
    .wrapper (scalar_observations (probe_checked q).2.2 h.pc grants (eff.fixed.live.trans h.active.live) h.active.placed)
  have imp : Impact l (stack start) (memory s) (memory (execute (probeFinish q) s)) := by
    rw [eff.same]
    exact .refl _ _ _
  have step : Motion start auth l s (endEvents q s) (execute (probeFinish q) s) :=
    ⟨run,h.active.advance run eff.fixed imp.keeps,eff.fixed,imp⟩
  exact ⟨⟨step,eff.same,h.advance step eff.pc eff.ptrs⟩,flag⟩

theorem Cursor.end_public (h : Related start other) (a : Cursor start auth l (compareAt q) i n k s) (b : Cursor other rights l (compareAt q) i n k t)
    (_p : (s.regs.get .rax == 0#64) = hit) (_d : (t.regs.get .rax == 0#64) = hit) :
    endEvents q s = endEvents q t := by
  have eq := Cursor.common h a b
  have pc := eq.1
  have ls := a.active.live
  have lt := b.active.live
  cases s
  cases t
  simp only at pc ls lt
  subst_vars
  cases q <;> rfl

#print axioms Cursor.end_read
#print axioms Cursor.end_public

end Crypto.BlsPairingCheck.X86_64
