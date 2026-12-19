import Proofs.BlsPairingCheck.ARMLoopData
import Proofs.BlsPairingCheck.ARMConjRun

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

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}

variable {f g : Fp12}

variable {xs : List Pair} {ys : List BlsMillerLoop.Pair} {answer : Bool}

theorem Launched.scan (a : Launched start l i n ys.length .miller s)
    (x : Scan l answer xs (memory s) f ys) :
    Scan l answer xs (memory (Site.miller.child start.pc s)) f ys :=
  x.dispatch a.dispatch a.active.fits a.active.access.frame

theorem ChildEntry.loop_result (h : ChildEntry start l i ys.length .miller s)
    (x : Scan l answer xs (memory s) f ys) (pos : 0 < ys.length)
    (r : BlsMillerLoop.ARM64.Outcome s t ys) :
    Returned s t ∧ Impact l (stack start) (memory s) (memory t) ∧
      Pending l t f (BlsMillerLoop.reference ys) := by
  have a : MillerArgs l ys.length s := h.args
  have v := h.access.frame
  obtain ⟨ret,hits,acc,kept⟩ := a.result (st := stack start) v h.fits
    (by change 2912 ≤ 3760;decide) h.stack pos x.balance.size r
  exact ⟨ret,hits,x.acc.keep v.acc kept,acc⟩

theorem Before.miller (h : Before start l i n ys.length .miller s) : Launched start l i n ys.length .miller s :=
  h.active.launch .miller h.pc (setup_miller h.ptrs)

theorem After.next_conj (h : After start l i n ys.length .miller s es t) (v : Travel start l s) :
    Before start l i n ys.length .conj t :=
  ⟨h.active,h.toMotion.travel v,h.pc,h.ptrs⟩

theorem ChildEntry.paired_loop (h : Related start other)
    (one : ChildEntry start l i ys.length .miller s) (two : ChildEntry other l i ys.length .miller t)
    (data : LoopData start l) (info : LoopData other l)
    (v : Travel start l s) (w : Travel other l t)
    (p : Scan l answer xs (memory s) f ys) (q : Scan l answer xs (memory t) f ys)
    (pos : 0 < ys.length) :
    ∃ u z es, es.length ≤ BlsMillerLoop.ARM64.instructionBound ys.length ∧
      Path start.pc s es u ∧ Path other.pc t es z ∧
      BlsMillerLoop.ARM64.Outcome s u ys ∧ BlsMillerLoop.ARM64.Outcome t z ys := by
  have a := one.miller_entry data v pos p.balance.size
  have b := two.miller_entry info w pos q.balance.size
  rw [← h.pc] at b
  exact Entered.miller_pair h a b one.toEntered two.toEntered p q

theorem Before.loop (h : Related start other)
    (one : Before start l i n ys.length .miller s) (two : Before other l i n ys.length .miller t)
    (data : LoopData start l) (info : LoopData other l)
    (p : Scan l answer xs (memory s) f ys) (q : Scan l answer xs (memory t) f ys)
    (pos : 0 < ys.length) :
    ∃ u z es, es.length ≤ 7 + BlsMillerLoop.ARM64.instructionBound ys.length ∧
      After start l i n ys.length .miller s es u ∧ After other l i n ys.length .miller t es z ∧
      Pending l u f (BlsMillerLoop.reference ys) ∧ Pending l z f (BlsMillerLoop.reference ys) := by
  have a := one.miller
  have b := two.miller
  obtain ⟨u,z,es,limit,left,right,r,m⟩ := ChildEntry.paired_loop h a.ready b.ready data info
    (a.travel one.travel) (b.travel two.travel) (a.scan p) (b.scan q) pos
  obtain ⟨ret,imp,first⟩ := a.ready.loop_result (a.scan p) pos r
  obtain ⟨back,changed,last⟩ := b.ready.loop_result (b.scan q) pos m
  have x := a.after_call left ret imp
  have y := b.after_call right back changed
  rw [← Before.events h one two] at y
  exact ⟨u,z,_,by rw [List.length_append];exact Nat.add_le_add (Site.miller.limit s) limit,
    x,y,first,last⟩

structure GroupData (start : Arm64.State) (l : Layout) : Prop where
  miller : LoopData start l
  conjugate : ConjData start l
  product : MulData start l

def groupBound (n : Nat) := (7 + BlsMillerLoop.ARM64.instructionBound n) + productBound

theorem Before.group (h : Related start other)
    (one : Before start l i n ys.length .miller s) (two : Before other l i n ys.length .miller t)
    (data : GroupData start l) (info : GroupData other l)
    (p : Scan l answer xs (memory s) f ys) (q : Scan l answer xs (memory t) f ys)
    (pos : 0 < ys.length) :
    ∃ u z es, es.length ≤ groupBound ys.length ∧
      After start l i n ys.length .mul s es u ∧ After other l i n ys.length .mul t es z ∧
      Acc (memory u) l.temp (flush f ys) ∧ Acc (memory z) l.temp (flush f ys) := by
  obtain ⟨r,m,front,lf,x,y,w,v⟩ := Before.loop h one two data.miller info.miller p q pos
  obtain ⟨u,z,back,lb,j,k',c,d⟩ :=
    Before.product h (x.next_conj one.travel) (y.next_conj two.travel)
      data.conjugate info.conjugate data.product info.product w v
  exact ⟨u,z,front ++ back,by rw [List.length_append];exact Nat.add_le_add lf lb,
    ⟨x.toMotion.append j.toMotion,j.pc,j.ptrs,j.row⟩,
    ⟨y.toMotion.append k'.toMotion,k'.pc,k'.ptrs,k'.row⟩,c,d⟩

#print axioms Launched.scan
#print axioms ChildEntry.loop_result
#print axioms Before.miller
#print axioms After.next_conj
#print axioms ChildEntry.paired_loop
#print axioms Before.loop
#print axioms Before.group

end Crypto.BlsPairingCheck.ARM64
