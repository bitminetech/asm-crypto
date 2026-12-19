import Proofs.BlsPairingCheck.ARMCopyEffect

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

open Crypto.BlsFp12Conjugate (copyWords)
variable {j : Nat}

structure Moving (start : Arm64.State) (l : Layout) (i n k j : Nat)
    (s : Arm64.State) (es : Trace) (t : Arm64.State) : Prop extends Motion start l s es t where
  cursor : Cursor start l (copyAt j) i n k t
  copied : memory t = copyWords (memory s) l.work l.temp j
  index : Index l j t

theorem Moving.at_word (a : Moving start l i n k j s es t) (hj : j < 72) :
    Cursor start l 488 i n k t := by
  have c := a.cursor
  rw [copyAt,if_neg (by omega)] at c
  exact c

theorem Moving.next_word (a : Moving start l i n k j s es t) (hj : j < 72) :
    Moving start l i n k (j+1) s (es ++ copyEvents t) (runDecoded wordCode t) := by
  have h := a.at_word hj
  have eff := h.move_word a.index hj
  have run : Path start.pc t (copyEvents t) (runDecoded wordCode t) :=
    fragment_exact (h.active.placed .wrapper) copy_checked.2 h.pc (eff.fixed.live.trans h.active.live)
  have v := h.active.access.frame
  have imp := stored_impact v h.active.fits (v.copy_dst hj) eff.wrote
  have step : Motion start l t (copyEvents t) (runDecoded wordCode t) :=
    ⟨run,h.active.advance run eff.fixed imp.keeps,eff.fixed,imp⟩
  refine ⟨a.toMotion.append step,h.advance step eff.pc eff.ptrs,?_,eff.idx⟩
  rw [eff.wrote,a.copied]
  exact transfer_next v hj _

theorem Moving.events {z : Arm64.State} (h : Related start other)
    (a : Moving start l i n k j s es u) (b : Moving other l i n k j t es z) (hj : j < 72) :
    copyEvents u = copyEvents z := by
  have one := a.at_word hj
  have two := b.at_word hj
  have eq := Cursor.common h one two
  rw [(one.move_word a.index hj).seen,(two.move_word b.index hj).seen,eq.1,eq.2]

theorem Cursor.copy_prefix (h : Related start other) (a : Cursor start l 480 i n k s) (b : Cursor other l 480 i n k t)
    (j : Nat) (hj : j ≤ 72) :
    ∃ u z es, es.length ≤ 3 + 6*j ∧ Moving start l i n k j s es u ∧ Moving other l i n k j t es z := by
  induction j with
  | zero =>
    obtain ⟨p,c,m,x⟩ := a.start_copy
    obtain ⟨q,d,w,y⟩ := b.start_copy
    have eq := Cursor.common h a b
    rw [← start_events eq.1 eq.2] at q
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

end Crypto.BlsPairingCheck.ARM64
