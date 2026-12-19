import Proofs.BlsPairingCheck.RISCVProbeFold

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

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)


theorem Cursor.stationary {off : Nat} (h : Cursor start sc l off i n k s) :
    Across start sc l i n k off s [] s :=
  ⟨⟨.nil _,h.active,.refl _,.refl _ _ _⟩,rfl,h⟩

theorem Cursor.read_prefix (h : Related start other) (a : Cursor start sc l (readAt q) i n k s) (b : Cursor other rc l (readAt q) i n k t)
    (p : Reading q l i 0 s) (d : Reading q l i 0 t) (allowed : q.allowed l i)
    (j : Nat) (fit : j ≤ q.words) :
    ∃ u z es, es.length ≤ 5*j ∧
      Across start sc l i n k (foldAt q j) s es u ∧ Across other rc l i n k (foldAt q j) t es z ∧
      Reading q l i j u ∧ Reading q l i j z := by
  induction j with
  | zero =>
    have pos : 0 ≠ q.words := by cases q <;> decide
    rw [foldAt,if_neg pos]
    exact ⟨s,t,[],le_refl _,a.stationary,b.stationary,p,d⟩
  | succ j ih =>
    have lt : j < q.words := fit
    obtain ⟨u,z,es,bound,x,y,read,otherRead⟩ := ih (by omega)
    rw [foldAt,if_neg (Nat.ne_of_lt lt)] at x y
    obtain ⟨left,c⟩ := x.cursor.next_read read allowed lt
    obtain ⟨right,w⟩ := y.cursor.next_read otherRead allowed lt
    have same := test_public (read.ready (x.cursor.active.readable allowed) lt)
      (otherRead.ready (y.cursor.active.readable allowed) lt)
      (Cursor.common h x.cursor y.cursor).1 (read.addr.trans otherRead.addr.symm)
    rw [← same] at right
    refine ⟨_,_,es ++ testEvents u,?_,x.then_do left,y.then_do right,c,w⟩
    rw [List.length_append]
    have := test_bound u
    omega

theorem Cursor.read_pair (h : Related start other) (a : Cursor start sc l (readAt q) i n k s) (b : Cursor other rc l (readAt q) i n k t)
    (p : Reading q l i 0 s) (d : Reading q l i 0 t) (allowed : q.allowed l i) :
    ∃ u z es, es.length ≤ 330 ∧
      Across start sc l i n k (compareAt q) s es u ∧ Across other rc l i n k (compareAt q) t es z ∧
      Reading q l i q.words u ∧ Reading q l i q.words z := by
  obtain ⟨u,z,es,bound,x,y,r,w⟩ := Cursor.read_prefix h a b p d allowed q.words (le_refl _)
  rw [foldAt,if_pos rfl] at x y
  exact ⟨u,z,es,bound.trans (by cases q <;> decide),x,y,r,w⟩

#print axioms Cursor.stationary
#print axioms Cursor.read_prefix
#print axioms Cursor.read_pair

end Crypto.BlsPairingCheck.RISCV64
