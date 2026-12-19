import Proofs.BlsPairingCheck.X86Moving
import Proofs.BlsPairingCheck.X86LoopRun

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

def batchBound := max (max (groupBound 1) (groupBound 2)) (max (groupBound 3) (groupBound 4))

theorem group_le (pos : 0 < k) (small : k ≤ 4) : groupBound k ≤ batchBound := by
  have cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  unfold batchBound
  rcases cases with rfl|rfl|rfl|rfl
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

def flushBound := batchBound + ((3 + 6*72) + 3)

structure Scanning (start : X86.Cpu) (auth : Authority) (l : Layout) (i n : Nat) (answer : Bool)
    (xs : List Pair) (f : Fp12) (ys : List BlsMillerLoop.Pair) (s : X86.Cpu) : Prop where
  cursor : Cursor start auth l (scanAt n) i n ys.length s
  scan : Scan l answer xs (memory s) f ys
  room : ys.length < 4
  empty : n = 0 → ys = []

structure Flushing (start : X86.Cpu) (auth : Authority) (l : Layout) (i n : Nat) (answer : Bool)
    (xs : List Pair) (f : Fp12) (s : X86.Cpu) (es : Trace) (t : X86.Cpu) : Prop extends Motion start auth l s es t where
  result : Scanning start auth l i n answer xs f [] t

theorem Cursor.flush_group (h : Related start other) (a : Cursor start auth l 799 i n ys.length s) (b : Cursor other rights l 799 i n ys.length t)
    (data : GroupData start auth l) (info : GroupData other rights l)
    (pa : Scan l answer xs (memory s) f ys) (pb : Scan l answer xs (memory t) f ys)
    (pos : 0 < ys.length) (fit : n < 2^64) :
    ∃ u z es, es.length ≤ flushBound ∧
      Flushing start auth l i n answer xs (flush f ys) s es u ∧
      Flushing other rights l i n answer xs (flush f ys) t es z := by
  obtain ⟨r,m,front,lim,x,y,ac,bc⟩ :=
    Before.group h (a.before (site := .miller)) (b.before (site := .miller)) data info pa pb pos
  have c : Cursor start auth l 870 i n ys.length r := a.advance x.toMotion x.pc x.ptrs
  have d : Cursor other rights l 870 i n ys.length m := b.advance y.toMotion y.pc y.ptrs
  obtain ⟨w,v,mid,bl,left,right⟩ := Cursor.copy_prefix h c d 72 (by decide)
  obtain ⟨u,z,back,kl,one,two⟩ := Cursor.restart_pair h left.cursor right.cursor fit
  refine ⟨u,z,front ++ (mid ++ back),?_,
    ⟨x.toMotion.append (left.toMotion.append one.toMotion),one.cursor,?_,by decide,fun _ => rfl⟩,
    ⟨y.toMotion.append (right.toMotion.append two.toMotion),two.cursor,?_,by decide,fun _ => rfl⟩⟩
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add (lim.trans (group_le pos pa.balance.size)) (Nat.add_le_add bl kl)
  · rw [one.same,left.copied]
    exact pa.copied ac
  · rw [two.same,right.copied]
    exact pb.copied bc

#print axioms group_le
#print axioms Cursor.flush_group

end Crypto.BlsPairingCheck.X86_64
