import Proofs.BlsPairingCheck.X86LoopData
import Proofs.BlsPairingCheck.X86ConjRun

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

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}

variable {f g : Fp12}

variable {xs : List Pair} {ys : List BlsMillerLoop.Pair} {answer : Bool}

theorem Launched.scan (a : Launched start auth l i n ys.length .miller s)
    (x : Scan l answer xs (memory s) f ys) :
    Scan l answer xs (memory (Site.miller.child start.rip s)) f ys :=
  x.dispatch a.dispatch a.active.fits a.active.access.frame

theorem ChildEntry.loop_result (h : ChildEntry start auth l i ys.length .miller s)
    (x : Scan l answer xs (memory s) f ys) (pos : 0 < ys.length)
    (r : BlsMillerLoop.X86_64.Outcome s t ys) :
    Returned s t ∧ Impact l (stack start) (memory s) (memory t) ∧
      Pending l t f (BlsMillerLoop.reference ys) := by
  have a : MillerArgs l ys.length s := h.args
  have v := h.access.frame
  obtain ⟨ret,hits,acc,kept⟩ := a.result (st := stack start) v h.fits
    (by change 2776 ≤ 3624;decide) h.stack pos x.balance.size r
  exact ⟨ret,hits,x.acc.keep v.acc kept,acc⟩

theorem Before.miller (h : Before start auth l i n ys.length .miller s) : Launched start auth l i n ys.length .miller s :=
  h.active.launch .miller h.pc (setup_miller h.ptrs h.active.live)

theorem After.next_conj (h : After start auth l i n ys.length .miller s es t) (v : Travel start l s) :
    Before start auth l i n ys.length .conj t :=
  ⟨h.active,h.toMotion.travel v,h.pc,h.ptrs⟩

theorem ChildEntry.paired_loop (h : Related start other)
    (one : ChildEntry start auth l i ys.length .miller s) (two : ChildEntry other rights l i ys.length .miller t)
    (data : LoopData start auth l) (info : LoopData other rights l)
    (v : Travel start l s) (w : Travel other l t)
    (p : Scan l answer xs (memory s) f ys) (q : Scan l answer xs (memory t) f ys)
    (pos : 0 < ys.length) :
    ∃ u z es, es.length ≤ BlsMillerLoop.X86_64.instructionBound ys.length ∧
      Path start auth s es u ∧ Path other rights t es z ∧
      BlsMillerLoop.X86_64.Outcome s u ys ∧ BlsMillerLoop.X86_64.Outcome t z ys := by
  have a := one.miller_entry data v pos p.balance.size
  have b := two.miller_entry info w pos q.balance.size
  have sub (t : Authority) : Subset t t := ⟨fun _ z => z,fun _ z => z,fun _ z => z⟩
  exact Entered.miller_pair h (sub auth) (sub rights) a b one.toEntered two.toEntered p q

theorem Before.loop (h : Related start other)
    (one : Before start auth l i n ys.length .miller s) (two : Before other rights l i n ys.length .miller t)
    (data : LoopData start auth l) (info : LoopData other rights l)
    (p : Scan l answer xs (memory s) f ys) (q : Scan l answer xs (memory t) f ys)
    (pos : 0 < ys.length) :
    ∃ u z es, es.length ≤ 7 + BlsMillerLoop.X86_64.instructionBound ys.length ∧
      After start auth l i n ys.length .miller s es u ∧ After other rights l i n ys.length .miller t es z ∧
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
  exact ⟨u,z,_,by rw [List.length_append];exact Nat.add_le_add (Site.miller.limit start.rip s) limit,
    x,y,first,last⟩

structure GroupData (start : X86.Cpu) (auth : Authority) (l : Layout) : Prop where
  miller : LoopData start auth l
  conjugate : ConjData start auth l
  product : MulData start auth l

def groupBound (n : Nat) := (7 + BlsMillerLoop.X86_64.instructionBound n) + productBound

theorem Before.group (h : Related start other)
    (one : Before start auth l i n ys.length .miller s) (two : Before other rights l i n ys.length .miller t)
    (data : GroupData start auth l) (info : GroupData other rights l)
    (p : Scan l answer xs (memory s) f ys) (q : Scan l answer xs (memory t) f ys)
    (pos : 0 < ys.length) :
    ∃ u z es, es.length ≤ groupBound ys.length ∧
      After start auth l i n ys.length .mul s es u ∧ After other rights l i n ys.length .mul t es z ∧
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

end Crypto.BlsPairingCheck.X86_64
