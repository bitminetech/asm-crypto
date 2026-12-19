import Proofs.BlsPairingCheck.RISCVLoopData
import Proofs.BlsPairingCheck.RISCVConjRun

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

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}

variable {f g : Fp12}

variable {xs : List Pair} {ys : List BlsMillerLoop.Pair} {answer : Bool}

theorem Launched.scan (a : Launched start sc l i n ys.length .miller s)
    (x : Scan l answer xs (memory s) f ys) :
    Scan l answer xs (memory (Site.miller.child start.pc s)) f ys :=
  x.dispatch a.dispatch a.active.fits a.active.access.frame

theorem ChildEntry.loop_result (h : ChildEntry start sc l i ys.length .miller s)
    (x : Scan l answer xs (memory s) f ys) (pos : 0 < ys.length)
    (r : BlsMillerLoop.RISCV64.Outcome s t ys) :
    Returned s t ∧ Impact l (stack start) (memory s) (memory t) ∧
      Pending l t f (BlsMillerLoop.reference ys) := by
  have a : MillerArgs l ys.length s := h.args
  have v := h.access.frame
  obtain ⟨ret,hits,acc,kept⟩ := a.result (st := stack start) v h.fits
    (by change 2896 ≤ 3840;decide) h.stack pos x.balance.size r
  exact ⟨ret,hits,x.acc.keep v.acc kept,acc⟩

theorem Before.miller (h : Before start sc l i n ys.length .miller s) : Launched start sc l i n ys.length .miller s :=
  h.active.launch .miller h.pc (setup_miller h.ptrs)

theorem After.next_conj (h : After start sc l i n ys.length .miller s es t) (v : Travel start l s) :
    Before start sc l i n ys.length .conj t :=
  ⟨h.active,h.toMotion.travel v,h.pc,h.ptrs⟩

theorem ChildEntry.paired_loop (h : Related start other)
    (one : ChildEntry start sc l i ys.length .miller s) (two : ChildEntry other rc l i ys.length .miller t)
    (data : LoopData start sc l) (info : LoopData other rc l)
    (v : Travel start l s) (w : Travel other l t)
    (p : Scan l answer xs (memory s) f ys) (q : Scan l answer xs (memory t) f ys)
    (pos : 0 < ys.length) :
    ∃ u z es, es.length ≤ BlsMillerLoop.RISCV64.instructionBound ys.length ∧
      Path start sc s es u ∧ Path other rc t es z ∧
      BlsMillerLoop.RISCV64.Outcome s u ys ∧ BlsMillerLoop.RISCV64.Outcome t z ys := by
  have a := one.miller_entry data v pos p.balance.size
  have b := two.miller_entry info w pos q.balance.size
  exact Entered.miller_pair h a b one.toEntered two.toEntered p q

theorem Before.loop (h : Related start other)
    (one : Before start sc l i n ys.length .miller s) (two : Before other rc l i n ys.length .miller t)
    (data : LoopData start sc l) (info : LoopData other rc l)
    (p : Scan l answer xs (memory s) f ys) (q : Scan l answer xs (memory t) f ys)
    (pos : 0 < ys.length) :
    ∃ u z es, es.length ≤ 7 + BlsMillerLoop.RISCV64.instructionBound ys.length ∧
      After start sc l i n ys.length .miller s es u ∧ After other rc l i n ys.length .miller t es z ∧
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

structure GroupData (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) : Prop where
  miller : LoopData start sc l
  conjugate : ConjData start l
  product : MulData start sc l

def groupBound (n : Nat) := (7 + BlsMillerLoop.RISCV64.instructionBound n) + productBound

theorem Before.group (h : Related start other)
    (one : Before start sc l i n ys.length .miller s) (two : Before other rc l i n ys.length .miller t)
    (data : GroupData start sc l) (info : GroupData other rc l)
    (p : Scan l answer xs (memory s) f ys) (q : Scan l answer xs (memory t) f ys)
    (pos : 0 < ys.length) :
    ∃ u z es, es.length ≤ groupBound ys.length ∧
      After start sc l i n ys.length .mul s es u ∧ After other rc l i n ys.length .mul t es z ∧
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

end Crypto.BlsPairingCheck.RISCV64
