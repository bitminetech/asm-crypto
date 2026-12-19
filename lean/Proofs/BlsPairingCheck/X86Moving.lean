import Proofs.BlsPairingCheck.X86CopyEffect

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

open Crypto.BlsFp12Conjugate (copyWords)
variable {j : Nat}
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)

structure Moving (start : X86.Cpu) (auth : Authority) (l : Layout) (i n k j : Nat)
    (s : X86.Cpu) (es : Trace) (t : X86.Cpu) : Prop extends Motion start auth l s es t where
  cursor : Cursor start auth l (copyAt j) i n k t
  copied : memory t = copyWords (memory s) l.work l.temp j
  index : Index l j t

theorem Moving.at_word (a : Moving start auth l i n k j s es t) (hj : j < 72) :
    Cursor start auth l 872 i n k t := by
  have c := a.cursor
  rw [copyAt,if_neg (by omega)] at c
  exact c

theorem Moving.next_word (a : Moving start auth l i n k j s es t) (hj : j < 72) :
    Moving start auth l i n k (j+1) s (es ++ copyEvents t) (execute wordCode t) := by
  have h := a.at_word hj
  have grants := h.copy_rights a.index hj
  have eff := h.move_word a.index hj
  have run : Path start auth t (copyEvents t) (execute wordCode t) :=
    .wrapper (scalar_observations copy_checked.2 h.pc grants (eff.fixed.live.trans h.active.live) h.active.placed)
  have v := h.active.access.frame
  have imp := stored_impact v h.active.fits (v.copy_dst hj) eff.wrote
  have step : Motion start auth l t (copyEvents t) (execute wordCode t) :=
    ⟨run,h.active.advance run eff.fixed imp.keeps,eff.fixed,imp⟩
  refine ⟨a.toMotion.append step,h.advance step eff.pc eff.ptrs,?_,eff.idx⟩
  rw [eff.wrote,a.copied]
  exact transfer_next v hj _

theorem Moving.events {z : X86.Cpu} (h : Related start other)
    (a : Moving start auth l i n k j s es u) (b : Moving other rights l i n k j t es z) (hj : j < 72) :
    copyEvents u = copyEvents z := by
  have one := a.at_word hj
  have two := b.at_word hj
  have eq := Cursor.common h one two
  exact word_observations eq.1 one.active.live two.active.live (a.index.idx.trans b.index.idx.symm)
    (one.ptrs.work.trans two.ptrs.work.symm)

theorem Cursor.copy_prefix (h : Related start other) (a : Cursor start auth l 870 i n k s) (b : Cursor other rights l 870 i n k t)
    (j : Nat) (hj : j ≤ 72) :
    ∃ u z es, es.length ≤ 3 + 6*j ∧ Moving start auth l i n k j s es u ∧ Moving other rights l i n k j t es z := by
  induction j with
  | zero =>
    obtain ⟨p,c,m,x⟩ := a.start_copy
    obtain ⟨q,d,w,y⟩ := b.start_copy
    have eq := Cursor.common h a b
    rw [← start_events eq.1] at q
    exact ⟨_,_,_,start_limit s,⟨p,c,m,x⟩,⟨q,d,w,y⟩⟩
  | succ j ih =>
    have lt : j < 72 := hj
    obtain ⟨u,z,es,bound,p,q⟩ := ih (by omega)
    have right := q.next_word lt
    rw [← Moving.events h p q lt] at right
    refine ⟨_,_,_,?_,p.next_word lt,right⟩
    rw [List.length_append]
    have := copy_limit u
    omega

#print axioms Moving.at_word
#print axioms Moving.next_word
#print axioms Moving.events
#print axioms Cursor.copy_prefix

end Crypto.BlsPairingCheck.X86_64
