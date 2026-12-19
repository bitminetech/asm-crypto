import Proofs.BlsPairingCheck.RISCVIteration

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


open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)
variable {xs rest : List Pair} {ys : List BlsMillerLoop.Pair} {p : Pair} {answer : Bool} {f : Fp12}
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

def walkBound (n : Nat) := rowBound * n + finalBound

theorem walk_succ (n : Nat) : walkBound (n+1) = rowBound + walkBound n := by
  rw [walkBound,walkBound,Nat.mul_succ,Nat.add_comm _ rowBound,Nat.add_assoc]

theorem Scanning.walk (h : Related start other)
    (d : ScanData start sc l xs) (e : ScanData other rc l xs)
    (final : FinalData start sc l) (last : FinalData other rc l)
    (a : Scanning start sc l i rest.length answer rest f ys s)
    (b : Scanning other rc l i rest.length answer rest f ys t)
    (eq : i + rest.length = l.count) (suffix : xs.drop i = rest) :
    ∃ u z es, es.length ≤ walkBound rest.length ∧
      Motion start sc l s es u ∧ Motion other rc l t es z ∧
      Cursor start sc l 322 l.count 0 0 u ∧ Cursor other rc l 322 l.count 0 0 z ∧
      values (memory u) l.temp = values (memory z) l.temp ∧
      (values (memory u) l.temp = oneValue ↔ answer = true) ∧
      (values (memory z) l.temp = oneValue ↔ answer = true) := by
  induction rest generalizing i f ys s t with
  | nil =>
    have done : ys = [] := a.empty rfl
    have atEnd : i = l.count := eq
    subst ys i
    rw [List.length_nil,walkBound,Nat.mul_zero,Nat.zero_add]
    exact Cursor.finish h a.cursor b.cursor final last a.scan b.scan
  | cons p rest ih =>
    have get := congrArg List.head? suffix
    rw [List.head?_drop,List.head?_cons] at get
    have bound := a.cursor.active.access.frame.count_lt
    rw [List.length_cons] at eq ⊢
    obtain ⟨r,m,front,_,_,lim,x,y,c,g⟩ :=
      Scanning.iterate h d e a b (by omega) get (by omega)
    have drop : xs.drop (i+1) = rest := by rw [← List.drop_drop,suffix];rfl
    obtain ⟨u,z,back,len,left,right,one,two,sameValues,v,w⟩ := ih c g (by omega) drop
    rw [walk_succ]
    exact ⟨u,z,front ++ back,by rw [List.length_append]; exact Nat.add_le_add lim len,
      x.append left,y.append right,one,two,sameValues,v,w⟩

def pairingBound (n : Nat) := 6 + walkBound n

theorem Cursor.pairing (h : Related start other)
    (d : ScanData start sc l xs) (e : ScanData other rc l xs)
    (final : FinalData start sc l) (last : FinalData other rc l)
    (a : Cursor start sc l 98 0 l.count 0 s) (b : Cursor other rc l 98 0 l.count 0 t)
    (one : values (memory s) l.work = oneValue) (two : values (memory t) l.work = oneValue) :
    ∃ u z es, es.length ≤ pairingBound l.count ∧
      Motion start sc l s es u ∧ Motion other rc l t es z ∧
      Cursor start sc l 322 l.count 0 0 u ∧ Cursor other rc l 322 l.count 0 0 z ∧
      values (memory u) l.temp = values (memory z) l.temp ∧
      (values (memory u) l.temp = oneValue ↔ reference xs = true) ∧
      (values (memory z) l.temp = oneValue ↔ reference xs = true) := by
  obtain ⟨r,m,front,lim,x,y⟩ := Cursor.begin_scan h a b a.active.access.frame.count_lt
  have ls : Scanning start sc l 0 xs.length (reference xs) xs Fp12.one [] r := by
    rw [d.input.count]
    exact ⟨x.cursor,Scan.start _ (by rw [x.same,one]),by decide,fun _ => rfl⟩
  have rs : Scanning other rc l 0 xs.length (reference xs) xs Fp12.one [] m := by
    rw [e.input.count]
    exact ⟨y.cursor,Scan.start _ (by rw [y.same,two]),by decide,fun _ => rfl⟩
  obtain ⟨u,z,back,len,left,right,c,g,sameValues,v,w⟩ :=
    Scanning.walk h d e final last ls rs (by rw [Nat.zero_add,d.input.count]) (by simp)
  rw [d.input.count] at len
  exact ⟨u,z,front ++ back,by rw [List.length_append];exact Nat.add_le_add lim len,
    x.toMotion.append left,y.toMotion.append right,c,g,sameValues,v,w⟩

#print axioms walk_succ
#print axioms Scanning.walk
#print axioms Cursor.pairing

end Crypto.BlsPairingCheck.RISCV64
