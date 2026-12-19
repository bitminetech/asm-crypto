import Proofs.BlsPairingCheck.X86Flush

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


open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)
variable {xs rest : List Pair} {ys : List BlsMillerLoop.Pair} {p : Pair} {answer : Bool} {f : Fp12}

structure Batch (start : X86.Cpu) (auth : Authority) (l : Layout) (i n : Nat) (answer : Bool)
    (xs : List Pair) (f : Fp12) (ys : List BlsMillerLoop.Pair) (s : X86.Cpu) : Prop where
  cursor : Cursor start auth l 771 i (n+1) ys.length s
  scan : Scan l answer xs (memory s) f ys

def resumeBound := 9 + flushBound

def nextAcc (n : Nat) (f : Fp12) (ys : List BlsMillerLoop.Pair) :=
  if n = 0 ∨ ys.length = 4 then flush f ys else f

def nextRows (n : Nat) (ys : List BlsMillerLoop.Pair) :=
  if n = 0 ∨ ys.length = 4 then [] else ys

theorem Batch.resume (h : Related start other)
    (a : Batch start auth l i n answer xs f ys s) (b : Batch other rights l i n answer xs f ys t)
    (data : GroupData start auth l) (info : GroupData other rights l) (fit : n < 2^64) :
    ∃ u z es, es.length ≤ resumeBound ∧
      Motion start auth l s es u ∧ Motion other rights l t es z ∧
      Scanning start auth l (i+1) n answer xs (nextAcc n f ys) (nextRows n ys) u ∧
      Scanning other rights l (i+1) n answer xs (nextAcc n f ys) (nextRows n ys) z := by
  have sz := a.scan.balance.size
  obtain ⟨r,m,front,lim,x,y⟩ := Cursor.resume_scan h a.cursor b.cursor fit sz
  have c := x.cursor
  have d := y.cursor
  have pa : Scan l answer xs (memory r) f ys := x.same.symm ▸ a.scan
  have pb : Scan l answer xs (memory m) f ys := y.same.symm ▸ b.scan
  have short : front.length ≤ resumeBound := lim.trans (Nat.le_add_right _ _)
  by_cases now : n = 0 ∨ ys.length = 4
  · rw [nextAcc,nextRows,if_pos now,if_pos now]
    rw [followAt,if_pos now,drainAt] at c d
    by_cases none : ys.length = 0
    · have last : n = 0 := now.resolve_right (by omega)
      have nil : ys = [] := List.length_eq_zero_iff.mp none
      rw [if_pos none] at c d
      subst ys n
      rw [empty]
      exact ⟨r,m,front,short,x.toMotion,y.toMotion,
        ⟨c,pa,by decide,fun _ => rfl⟩,⟨d,pb,by decide,fun _ => rfl⟩⟩
    · rw [if_neg none] at c d
      obtain ⟨u,z,back,cap,left,right⟩ := Cursor.flush_group h c d data info pa pb (by omega) fit
      exact ⟨u,z,front ++ back,by rw [List.length_append]; exact Nat.add_le_add lim cap,
        x.toMotion.append left.toMotion,y.toMotion.append right.toMotion,left.result,right.result⟩
  · rw [nextAcc,nextRows,if_neg now,if_neg now]
    rw [followAt,if_neg now] at c d
    have hn : n ≠ 0 := fun e => now (.inl e)
    have room : ys.length < 4 := Nat.lt_of_le_of_ne sz (fun e => now (.inr e))
    refine ⟨r,m,front,short,x.toMotion,y.toMotion,
      ⟨?_,pa,room,fun e => (hn e).elim⟩,⟨?_,pb,room,fun e => (hn e).elim⟩⟩
    · rwa [scanAt,if_neg hn]
    · rwa [scanAt,if_neg hn]

#print axioms Batch.resume

end Crypto.BlsPairingCheck.X86_64
