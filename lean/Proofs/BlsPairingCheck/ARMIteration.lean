import Proofs.BlsPairingCheck.ARMProbeRun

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
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

structure ScanData (start : Arm64.State) (l : Layout) (xs : List Pair) : Prop where
  input : Input l (memory start) xs
  affine : AffineData start l
  group : GroupData start l

theorem Cursor.focus {off : Nat} (h : Cursor start l off i n k s) (d : Input l (memory start) xs)
    (hi : i < l.count) (get : xs[i]? = some p) :
    readPair (memory s) (l.current i) = p ∧ p.Valid := by
  have v := h.active.access.frame
  have now := d.keep v (h.travel.kept.input v)
  have fit : i < xs.length := hi.trans_eq d.count.symm
  rw [List.getElem?_eq_getElem fit] at get
  cases Option.some.inj get
  exact now.contents i fit

def rowsAfter (ys : List BlsMillerLoop.Pair) (p : Pair) := if p.skip then ys else ys ++ [pack p]

theorem Scanning.load (h : Related start other)
    (d : ScanData start l xs) (e : ScanData other l xs)
    (a : Scanning start l i (n+1) answer (p :: rest) f ys s)
    (b : Scanning other l i (n+1) answer (p :: rest) f ys t)
    (hi : i < l.count) (get : xs[i]? = some p) :
    ∃ u z es, es.length ≤ 670 + addBound ∧
      Motion start l s es u ∧ Motion other l t es z ∧
      Batch start l i n answer rest f (rowsAfter ys p) u ∧
      Batch other l i n answer rest f (rowsAfter ys p) z := by
  have ac := a.cursor
  have bc := b.cursor
  rw [scanAt,if_neg (Nat.succ_ne_zero n)] at ac bc
  obtain ⟨left,valid⟩ := ac.focus d.input hi get
  have right := (bc.focus e.input hi get).1
  obtain ⟨r,m,front,lim,x,y⟩ := Cursor.probe_pair h ac bc hi valid left right
  have ls : Scan l answer (p :: rest) (memory r) f ys := x.same.symm ▸ a.scan
  have rs : Scan l answer (p :: rest) (memory m) f ys := y.same.symm ▸ b.scan
  cases ignore : p.skip with
  | true =>
    rw [ignore] at x y
    rw [rowsAfter,if_pos ignore]
    exact ⟨r,m,front,lim.trans (Nat.le_add_right _ _),x.toMotion,y.toMotion,
      ⟨x.cursor,ls.skip ignore⟩,⟨y.cursor,rs.skip ignore⟩⟩
  | false =>
    rw [ignore] at x y
    rw [rowsAfter,ignore,if_neg (by decide)]
    obtain ⟨u,z,back,cap,w,v,c,g⟩ := Cursor.queue h x.cursor y.cursor d.affine e.affine
      d.input e.input ls rs hi a.room get ignore
    exact ⟨u,z,front ++ back,by rw [List.length_append]; exact Nat.add_le_add lim cap,
      x.toMotion.append w,y.toMotion.append v,c,g⟩

def rowBound := (670 + addBound) + resumeBound

theorem Scanning.iterate (h : Related start other)
    (d : ScanData start l xs) (e : ScanData other l xs)
    (a : Scanning start l i (n+1) answer (p :: rest) f ys s)
    (b : Scanning other l i (n+1) answer (p :: rest) f ys t)
    (hi : i < l.count) (get : xs[i]? = some p) (fit : n < 2^64) :
    ∃ u z es g rows, es.length ≤ rowBound ∧
      Motion start l s es u ∧ Motion other l t es z ∧
      Scanning start l (i+1) n answer rest g rows u ∧
      Scanning other l (i+1) n answer rest g rows z := by
  obtain ⟨r,m,front,lim,x,y,left,right⟩ := Scanning.load h d e a b hi get
  obtain ⟨u,z,back,cap,w,v,c,g⟩ := Batch.resume h left right d.group e.group fit
  exact ⟨u,z,front ++ back,_,_,by rw [List.length_append]; exact Nat.add_le_add lim cap,
    x.append w,y.append v,c,g⟩

#print axioms Cursor.focus
#print axioms Scanning.load
#print axioms Scanning.iterate

end Crypto.BlsPairingCheck.ARM64
