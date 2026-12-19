import Proofs.BlsPairingCheck.X86ProbeFold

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


theorem Cursor.stationary {off : Nat} (h : Cursor start auth l off i n k s) :
    Across start auth l i n k off s [] s :=
  ⟨⟨.nil _,h.active,.refl _,.refl _ _ _⟩,rfl,h⟩

omit [FeatureProfile] in
theorem probe_size (q : Probe) : (probeCount q) = q.words ∧
    BitVec.ofNat 64 (readAt q) + BitVec.ofNat 64 (7 * probeCount q) =
      BitVec.ofNat 64 (compareAt q) ∧ 5 * probeCount q ≤ 330 := by
  cases q <;> decide +kernel

theorem Cursor.read_all (h : Cursor start auth l (readAt q) i n k s)
    (c : Reading q l i 0 s) (allowed : q.allowed l i) :
    let t := execute (probeWords (probeCount q)) s
    Across start auth l i n k (compareAt q) s (observations (probeWords (probeCount q)) s) t ∧ Reading q l i q.words t := by
  have sz := probe_size q
  have eff := h.fold_words c allowed (probeCount q) (le_of_eq sz.1)
  have run : Path start auth s (observations (probeWords (probeCount q)) s) (execute (probeWords (probeCount q)) s) :=
    .wrapper (scalar_observations (probe_checked q).2.1 h.pc eff.grants (eff.fixed.live.trans h.active.live) h.active.placed)
  have imp : Impact l (stack start) (memory s) (memory (execute (probeWords (probeCount q)) s)) := by
    rw [eff.same]
    exact .refl _ _ _
  have step : Motion start auth l s (observations (probeWords (probeCount q)) s) (execute (probeWords (probeCount q)) s) :=
    ⟨run,h.active.advance run eff.fixed imp.keeps,eff.fixed,imp⟩
  refine ⟨⟨step,eff.same,h.advance step ?_ eff.ptrs⟩,sz.1 ▸ eff.reading⟩
  rw [eff.pc,h.pc,BitVec.add_assoc,sz.2.1]

theorem Cursor.read_pair (h : Related start other) (a : Cursor start auth l (readAt q) i n k s) (b : Cursor other rights l (readAt q) i n k t)
    (p : Reading q l i 0 s) (d : Reading q l i 0 t) (allowed : q.allowed l i) :
    ∃ u z es, es.length ≤ 330 ∧
      Across start auth l i n k (compareAt q) s es u ∧ Across other rights l i n k (compareAt q) t es z ∧
      Reading q l i q.words u ∧ Reading q l i q.words z := by
  have sz := probe_size q
  obtain ⟨same,bound⟩ := Cursor.fold_events h a b p d allowed (probeCount q) (le_of_eq sz.1)
  obtain ⟨x,y⟩ := a.read_all p allowed
  obtain ⟨u,v⟩ := b.read_all d allowed
  rw [← same] at u
  exact ⟨_,_,_,bound.trans sz.2.2,x,u,y,v⟩

#print axioms Cursor.stationary
#print axioms probe_size
#print axioms Cursor.read_all
#print axioms Cursor.read_pair

end Crypto.BlsPairingCheck.X86_64
