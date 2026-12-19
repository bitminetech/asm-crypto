import Proofs.BlsPairingCheck.RISCVCompareFold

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
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)

variable {b : Word}
variable {src : Word}

theorem Cursor.check_prefix (h : Related start other) (a : Cursor start sc l 344 i n k s) (b : Cursor other rc l 344 i n k t)
    (p : Comparing l src 0 s) (d : Comparing l src 0 t)
    (ls : CheckSpan s l.temp src) (rs : CheckSpan t l.temp src)
    (j : Nat) (fit : j ≤ 6) :
    ∃ u z es, es.length ≤ 8*j ∧
      Across start sc l i n k (cmpAt j) s es u ∧ Across other rc l i n k (cmpAt j) t es z ∧
      Comparing l src j u ∧ Comparing l src j z := by
  induction j with
  | zero => exact ⟨s,t,[],le_refl _,a.stationary,b.stationary,p,d⟩
  | succ j ih =>
    have lt : j < 6 := fit
    obtain ⟨u,z,es,bound,x,y,read,otherRead⟩ := ih (by omega)
    rw [cmpAt,if_neg (Nat.ne_of_lt lt)] at x y
    obtain ⟨left,c⟩ := x.cursor.next_check read (ls.keep x.same) lt
    obtain ⟨right,w⟩ := y.cursor.next_check otherRead (rs.keep y.same) lt
    have same := cmp_public (read.ready (ls.keep x.same) lt)
      (otherRead.ready (rs.keep y.same) lt)
      (Cursor.common h x.cursor y.cursor).1 (read.left.trans otherRead.left.symm)
      (read.right.trans otherRead.right.symm)
    rw [← same] at right
    refine ⟨_,_,es ++ cmpEvents u,?_,x.then_do left,y.then_do right,c,w⟩
    rw [List.length_append]
    have := cmp_limit u
    omega

theorem Cursor.check_pair (h : Related start other) (a : Cursor start sc l 344 i n k s) (b : Cursor other rc l 344 i n k t)
    (p : Comparing l src 0 s) (d : Comparing l src 0 t)
    (ls : CheckSpan s l.temp src) (rs : CheckSpan t l.temp src) :
    ∃ u z es, es.length ≤ 48 ∧
      Across start sc l i n k 370 s es u ∧ Across other rc l i n k 370 t es z ∧
      Comparing l src 6 u ∧ Comparing l src 6 z := by
  exact Cursor.check_prefix h a b p d ls rs 6 (by decide)

theorem Cursor.differences (h : Related start other) (a : Cursor start sc l 322 i n k s) (b : Cursor other rc l 322 i n k t)
    (ls : OneData start sc l) (rs : OneData other rc l) :
    ∃ u z es, es.length ≤ 55 ∧
      Across start sc l i n k 370 s es u ∧ Across other rc l i n k 370 t es z ∧
      Comparing l (oneBase start.pc) 6 u ∧ Comparing l (oneBase other.pc) 6 z := by
  obtain ⟨x,p⟩ := a.start_check
  obtain ⟨y,d⟩ := b.start_check
  have pos := Cursor.common h a b
  have same := check_public pos.1
  rw [← same] at y
  have sa := x.cursor.check_span ls
  have sb := y.cursor.check_span rs
  rw [← h.pc] at d sb
  obtain ⟨u,z,back,bound,g,w,r,m⟩ := Cursor.check_pair h x.cursor y.cursor p d sa sb
  rw [h.pc] at m
  exact ⟨_,_,_,by rw [List.length_append];exact Nat.add_le_add (check_limit s) bound,
    x.then_do g,y.then_do w,r,m⟩

#print axioms Cursor.check_prefix
#print axioms Cursor.check_pair
#print axioms Cursor.differences

end Crypto.BlsPairingCheck.RISCV64
