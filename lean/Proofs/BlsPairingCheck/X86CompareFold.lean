import Proofs.BlsPairingCheck.X86CompareTrace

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
structure ComparedPrefix (auth : Authority) (src : Word) (l : Layout) (i n k j : Nat) (s t : X86.Cpu) : Prop where
  fixed : Preserved s t
  same : memory t = memory s
  ptrs : Pointers l i n k t
  pc : t.rip = s.rip + BitVec.ofNat 64 (17*j)
  reading : Comparing l src (j) t
  grants : Crypto.BlsFp12CyclotomicPow.X86_64.Grants auth (checks j) s

theorem ComparedPrefix.ready (h : Cursor start auth l 962 i n k s)
    (allowed : CheckSpan auth s l.temp src)
    (v : ComparedPrefix auth src l i n k j s t) (fit : j + 1 ≤ 6) : CheckReady auth t :=
  v.reading.ready (allowed.keep v.same) fit (v.fixed.live.trans h.active.live)

theorem Cursor.compare_words (h : Cursor start auth l 962 i n k s)
    (c : Comparing l src 0 s) (allowed : CheckSpan auth s l.temp src)
    (j : Nat) (fit : j ≤ 6) : ComparedPrefix auth src l i n k j s (execute (checks j) s) := by
  induction j with
  | zero =>
    exact ⟨.refl _,rfl,h.ptrs,by simp [checks,execute],c,trivial⟩
  | succ j ih =>
    have prev := ih (by omega)
    have ok := ComparedPrefix.ready h allowed prev (by omega)
    have e := ok.effect prev.ptrs
    rw [checks_next,execute_append]
    refine ⟨prev.fixed.trans e.fixed,e.same.trans prev.same,e.ptrs,?_,?_,?_⟩
    · rw [e.pc,prev.pc,BitVec.add_assoc,Nat.mul_succ,BitVec.ofNat_add]
    · exact prev.reading.next e
    · rw [checks_next,joined]; exact ⟨prev.grants,ok.grants⟩

theorem Cursor.compare_events (h : Related start other) (a : Cursor start auth l 962 i n k s) (b : Cursor other rights l 962 i n k t)
    (p : Comparing l src 0 s) (d : Comparing l src 0 t) (allowed : CheckSpan auth s l.temp src) (allowed2 : CheckSpan rights t l.temp src)
    (j : Nat) (fit : j ≤ 6) :
    observations (checks j) s = observations (checks j) t ∧ (observations (checks j) s).length ≤ 8*j := by
  induction j with
  | zero => exact ⟨rfl,by simp [checks,observations]⟩
  | succ j ih =>
    obtain ⟨events,lim⟩ := ih (by omega)
    have x := a.compare_words p allowed j (by omega)
    have y := b.compare_words d allowed2 j (by omega)
    have v := ComparedPrefix.ready a allowed x (by omega)
    have w := ComparedPrefix.ready b allowed2 y (by omega)
    have eq := Cursor.common h a b
    have next := cmp_public v w (by rw [x.pc,y.pc,eq.1])
      (x.reading.left.trans y.reading.left.symm) (x.reading.right.trans y.reading.right.symm)
    unfold cmpEvents at next
    rw [checks_next,observations_append,observations_append]
    refine ⟨congrArg₂ List.append events next,?_⟩
    rw [List.length_append]
    have step := cmp_limit (execute (checks j) s)
    unfold cmpEvents at step
    omega

#print axioms ComparedPrefix.ready
#print axioms Cursor.compare_words
#print axioms Cursor.compare_events

end Crypto.BlsPairingCheck.X86_64
