import Proofs.BlsPairingCheck.X86ProbeStep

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

structure Folded (auth : Authority) (q : Probe) (l : Layout) (i n k j : Nat) (s t : X86.Cpu) : Prop where
  fixed : Preserved s t
  same : memory t = memory s
  ptrs : Pointers l i n k t
  pc : t.rip = s.rip + BitVec.ofNat 64 (7*j)
  reading : Reading q l i (j) t
  grants : Crypto.BlsFp12CyclotomicPow.X86_64.Grants auth (probeWords j) s

theorem Folded.ready (h : Cursor start auth l (readAt q) i n k s)
    (allowed : q.allowed l i)
    (v : Folded auth q l i n k j s t) (fit : j + 1 ≤ q.words) : TestReady auth t :=
  v.reading.ready ((h.active.readable allowed).keep v.same) fit (v.fixed.live.trans h.active.live)

theorem Cursor.fold_words (h : Cursor start auth l (readAt q) i n k s)
    (c : Reading q l i 0 s) (allowed : q.allowed l i)
    (j : Nat) (fit : j ≤ q.words) : Folded auth q l i n k j s (execute (probeWords j) s) := by
  induction j with
  | zero =>
    exact ⟨.refl _,rfl,h.ptrs,by simp [probeWords,execute],c,trivial⟩
  | succ j ih =>
    have prev := ih (by omega)
    have ok := Folded.ready h allowed prev (by omega)
    have e := ok.effect prev.ptrs
    rw [probe_succ,execute_append]
    refine ⟨prev.fixed.trans e.fixed,e.same.trans prev.same,e.ptrs,?_,?_,?_⟩
    · rw [e.pc,prev.pc,BitVec.add_assoc,Nat.mul_succ,BitVec.ofNat_add]
    · exact prev.reading.step e
    · rw [probe_succ,joined]; exact ⟨prev.grants,ok.grants⟩

theorem Cursor.fold_events (h : Related start other) (a : Cursor start auth l (readAt q) i n k s) (b : Cursor other rights l (readAt q) i n k t)
    (p : Reading q l i 0 s) (d : Reading q l i 0 t) (allowed : q.allowed l i)
    (j : Nat) (fit : j ≤ q.words) :
    observations (probeWords j) s = observations (probeWords j) t ∧ (observations (probeWords j) s).length ≤ 5*j := by
  induction j with
  | zero => exact ⟨rfl,by simp [probeWords,observations]⟩
  | succ j ih =>
    obtain ⟨events,lim⟩ := ih (by omega)
    have x := a.fold_words p allowed j (by omega)
    have y := b.fold_words d allowed j (by omega)
    have v := Folded.ready a allowed x (by omega)
    have w := Folded.ready b allowed y (by omega)
    have eq := Cursor.common h a b
    have next := test_public v w (by rw [x.pc,y.pc,eq.1])
      (x.reading.addr.trans y.reading.addr.symm)
    unfold testEvents at next
    rw [probe_succ,observations_append,observations_append]
    refine ⟨congrArg₂ List.append events next,?_⟩
    rw [List.length_append]
    have step := test_bound (execute (probeWords j) s)
    unfold testEvents at step
    omega

#print axioms Folded.ready
#print axioms Cursor.fold_words
#print axioms Cursor.fold_events

end Crypto.BlsPairingCheck.X86_64
