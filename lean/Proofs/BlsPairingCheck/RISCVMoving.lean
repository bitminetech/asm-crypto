import Proofs.BlsPairingCheck.RISCVCopyEffect

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

open Crypto.BlsFp12Conjugate (copyWords)
variable {j : Nat}
open Crypto.RISCV64 (Branch)

structure Moving (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) (i n k j : Nat)
    (s : Crypto.RISCV64.CPU) (es : Trace) (t : Crypto.RISCV64.CPU) : Prop extends Motion start sc l s es t where
  cursor : Cursor start sc l (copyAt j) i n k t
  copied : memory t = copyWords (memory s) l.work l.temp j
  index : Index l j t

theorem Moving.at_word (a : Moving start sc l i n k j s es t) (hj : j < 72) :
    Cursor start sc l 274 i n k t := by
  have c := a.cursor
  rw [copyAt,if_neg (by omega)] at c
  exact c

theorem Moving.next_word (a : Moving start sc l i n k j s es t) (hj : j < 72) :
    Moving start sc l i n k (j+1) s (es ++ copyEvents t) (runDecoded wordCode t) := by
  have h := a.at_word hj
  have grants := h.copy_rights a.index hj
  have eff := h.move_word a.index hj
  have run : Path start sc t (copyEvents t) (runDecoded wordCode t) :=
    fragment_exact h.active.placed h.active.perm copy_checked.2 h.pc grants
  have v := h.active.access.frame
  have imp := stored_impact v h.active.fits (v.copy_dst hj) eff.wrote
  have step : Motion start sc l t (copyEvents t) (runDecoded wordCode t) :=
    ⟨run,h.active.advance run eff.fixed imp.keeps,eff.fixed,imp⟩
  refine ⟨a.toMotion.append step,h.advance step eff.pc eff.ptrs,?_,eff.idx⟩
  rw [eff.wrote,a.copied]
  exact transfer_next v hj _

theorem Moving.events {z : Crypto.RISCV64.CPU} (h : Related start other)
    (a : Moving start sc l i n k j s es u) (b : Moving other rc l i n k j t es z) (hj : j < 72) :
    copyEvents u = copyEvents z := by
  have one := a.at_word hj
  have two := b.at_word hj
  have eq := Cursor.common h one two
  exact congrArg nativeEvents (word_observations eq.1 (a.index.src.trans b.index.src.symm)
    (a.index.dst.trans b.index.dst.symm))

theorem Cursor.copy_prefix (h : Related start other) (a : Cursor start sc l 264 i n k s) (b : Cursor other rc l 264 i n k t)
    (j : Nat) (hj : j ≤ 72) :
    ∃ u z es, es.length ≤ 3 + 6*j ∧ Moving start sc l i n k j s es u ∧ Moving other rc l i n k j t es z := by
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

end Crypto.BlsPairingCheck.RISCV64
