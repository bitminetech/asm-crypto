import Proofs.BlsPairingCheck.X86CompareFold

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
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)

variable {b : Word}
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations_append)
open Crypto.BlsMillerLoop.X86_64 (joined)
variable {src : Word}

theorem Cursor.check_all (h : Cursor start auth l 962 i n k s)
    (c : Comparing l src 0 s) (allowed : CheckSpan auth s l.temp src) :
    let t := execute (checks 6) s
    Across start auth l i n k 1064 s (observations (checks 6) s) t ∧ Comparing l src 6 t := by
  have eff := h.compare_words c allowed 6 (by decide)
  have run : Path start auth s (observations (checks 6) s) (execute (checks 6) s) :=
    .wrapper (scalar_observations comparison_checked.2.1 h.pc eff.grants (eff.fixed.live.trans h.active.live) h.active.placed)
  have imp : Impact l (stack start) (memory s) (memory (execute (checks 6) s)) := by
    rw [eff.same]
    exact .refl _ _ _
  have step : Motion start auth l s (observations (checks 6) s) (execute (checks 6) s) :=
    ⟨run,h.active.advance run eff.fixed imp.keeps,eff.fixed,imp⟩
  refine ⟨⟨step,eff.same,h.advance step ?_ eff.ptrs⟩,eff.reading⟩
  rw [eff.pc,h.pc,BitVec.add_assoc]
  rfl

theorem Cursor.check_pair (h : Related start other) (a : Cursor start auth l 962 i n k s) (b : Cursor other rights l 962 i n k t)
    (p : Comparing l src 0 s) (d : Comparing l src 0 t)
    (ls : CheckSpan auth s l.temp src) (rs : CheckSpan rights t l.temp src) :
    ∃ u z es, es.length ≤ 48 ∧
      Across start auth l i n k 1064 s es u ∧ Across other rights l i n k 1064 t es z ∧
      Comparing l src 6 u ∧ Comparing l src 6 z := by
  obtain ⟨same,bound⟩ := Cursor.compare_events h a b p d ls rs 6 (by decide)
  obtain ⟨x,y⟩ := a.check_all p ls
  obtain ⟨u,v⟩ := b.check_all d rs
  rw [← same] at u
  exact ⟨_,_,_,bound.trans (by decide),x,u,y,v⟩

theorem Cursor.differences (h : Related start other) (a : Cursor start auth l 943 i n k s) (b : Cursor other rights l 943 i n k t)
    (ls : OneData start auth l) (rs : OneData other rights l) :
    ∃ u z es, es.length ≤ 55 ∧
      Across start auth l i n k 1064 s es u ∧ Across other rights l i n k 1064 t es z ∧
      Comparing l (oneBase start.rip) 6 u ∧ Comparing l (oneBase other.rip) 6 z := by
  obtain ⟨x,p⟩ := a.start_check
  obtain ⟨y,d⟩ := b.start_check
  have pos := Cursor.common h a b
  have same := check_public pos.1 a.active.live b.active.live
  rw [← same] at y
  have sa := x.cursor.check_span ls
  have sb := y.cursor.check_span rs
  rw [← h.pc] at d sb
  obtain ⟨u,z,back,bound,g,w,r,m⟩ := Cursor.check_pair h x.cursor y.cursor p d sa sb
  rw [h.pc] at m
  exact ⟨_,_,_,by rw [List.length_append];exact Nat.add_le_add (check_limit s) bound,
    x.then_do g,y.then_do w,r,m⟩

#print axioms Cursor.check_all
#print axioms Cursor.check_pair
#print axioms Cursor.differences

end Crypto.BlsPairingCheck.X86_64
