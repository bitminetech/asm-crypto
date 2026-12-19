import Proofs.BlsPairingCheck.ARMMoving
import Proofs.BlsPairingCheck.ARMLoopRun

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

structure Scanning (start : Arm64.State) (l : Layout) (i n : Nat) (answer : Bool)
    (xs : List Pair) (f : Fp12) (ys : List BlsMillerLoop.Pair) (s : Arm64.State) : Prop where
  cursor : Cursor start l (scanAt n) i n ys.length s
  scan : Scan l answer xs (memory s) f ys
  room : ys.length < 4
  empty : n = 0 → ys = []

structure Flushing (start : Arm64.State) (l : Layout) (i n : Nat) (answer : Bool)
    (xs : List Pair) (f : Fp12) (s : Arm64.State) (es : Trace) (t : Arm64.State) : Prop extends Motion start l s es t where
  result : Scanning start l i n answer xs f [] t

theorem Cursor.flush_group (h : Related start other) (a : Cursor start l 432 i n ys.length s) (b : Cursor other l 432 i n ys.length t)
    (data : GroupData start l) (info : GroupData other l)
    (pa : Scan l answer xs (memory s) f ys) (pb : Scan l answer xs (memory t) f ys)
    (pos : 0 < ys.length) (fit : n < 2^64) :
    ∃ u z es, es.length ≤ flushBound ∧
      Flushing start l i n answer xs (flush f ys) s es u ∧
      Flushing other l i n answer xs (flush f ys) t es z := by
  obtain ⟨r,m,front,lim,x,y,ac,bc⟩ :=
    Before.group h (a.before (site := .miller)) (b.before (site := .miller)) data info pa pb pos
  have c : Cursor start l 480 i n ys.length r := a.advance x.toMotion x.pc x.ptrs
  have d : Cursor other l 480 i n ys.length m := b.advance y.toMotion y.pc y.ptrs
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

end Crypto.BlsPairingCheck.ARM64
