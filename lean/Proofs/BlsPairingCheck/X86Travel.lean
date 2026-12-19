import Proofs.BlsPairingCheck.X86AffineTable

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

structure Travel (start : X86.Cpu) (l : Layout) (s : X86.Cpu) : Prop where
  kept : Keeps l (stack start).full (memory start) (memory s)

theorem Travel.advance (v : Travel start l s) (_path : Path start auth s es t)
    (h : Keeps l (stack start).full (memory s) (memory t)) : Travel start l t :=
  ⟨v.kept.trans h⟩

theorem Launched.travel (a : Launched start auth l i n k site s) (v : Travel start l s) :
    Travel start l (site.child start.rip s) :=
  v.advance a.path a.impact.keeps

structure AffineData (start : X86.Cpu) (auth : Authority) (l : Layout) : Prop where
  wx : ∀ p, auth.executable p → ¬auth.writable p
  g1 : ∀ s : X86.Cpu, s.rip = (g1Base start.rip) → G1Table start s auth l
  g2 : ∀ s : X86.Cpu, s.rip = (g2Base start.rip) → G2Table start s auth l

theorem ChildEntry.g1_invocation (h : ChildEntry start auth l i k .g1 s)
    (data : AffineData start auth l) (v : Travel start l s)
    (hi : i < l.count) (hk : k < 4) (valid : (readPair (memory s) (l.current i)).Valid) :
    ∃ c : BlsG1Affine.X86_64.Invocation (g1Base start.rip), c.cpu = s ∧ Subset c.authority auth := by
  obtain ⟨c,eq,g⟩ := h.g1_call hi hk valid (data.g1 s h.target) v.kept data.wx
  exact ⟨c,eq,by rw [g];exact BlsFp6Mul.X86_64.restriction_subset _ _⟩

theorem ChildEntry.g2_invocation (h : ChildEntry start auth l i k .g2 s)
    (data : AffineData start auth l) (v : Travel start l s)
    (hi : i < l.count) (hk : k < 4) (valid : (readPair (memory s) (l.current i)).Valid) :
    ∃ c : BlsG2Affine.X86_64.Invocation (g2Base start.rip), c.cpu = s ∧ Subset c.authority auth := by
  obtain ⟨c,eq,g⟩ := h.g2_call hi hk valid (data.g2 s h.target) v.kept data.wx
  exact ⟨c,eq,by rw [g];exact BlsFp6Mul.X86_64.restriction_subset _ _⟩

#print axioms Travel.advance
#print axioms Launched.travel
#print axioms ChildEntry.g1_invocation
#print axioms ChildEntry.g2_invocation

end Crypto.BlsPairingCheck.X86_64
