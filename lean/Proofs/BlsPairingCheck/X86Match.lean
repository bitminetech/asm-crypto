import Proofs.BlsPairingCheck.X86CompareEnd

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
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {answer : Bool}

theorem Cursor.compare_result (h : Related start other) (a : Cursor start auth l 943 i n k s) (b : Cursor other rights l 943 i n k t)
    (ls : OneData start auth l) (rs : OneData other rights l)
    (same : values (memory s) l.temp = values (memory t) l.temp)
    (result : values (memory s) l.temp = oneValue ↔ answer = true) :
    ∃ u z es, es.length ≤ 392 ∧
      Across start auth l i n k 1547 s es u ∧ Across other rights l i n k 1547 t es z ∧
      zeroFlag u = answer ∧ zeroFlag z = answer := by
  obtain ⟨u,z,front,len,x,y,r,m⟩ := Cursor.differences h a b ls rs
  have left := (x.cursor.one_access ls).1
  have right := (y.cursor.one_access rs).1
  have eq : values (memory u) l.temp = values (memory z) l.temp := by rw [x.same,y.same,same]
  have first := left.same_first right eq
  have ra := left.matches i (answer := answer) (by rw [x.same];exact result)
  have rb := right.matches i (answer := answer) (by rw [← eq,x.same];exact result)
  let hit := firstMatches (memory u) l.temp (oneBase start.rip)
  have p : (u.regs.get .rax == 0#64) = hit := by rw [r.value];rfl
  have d : (z.regs.get .rax == 0#64) = hit := by rw [m.value];exact first.symm
  have events := Cursor.first_public h x.cursor y.cursor p d
  obtain ⟨lft,f⟩ := x.cursor.first_read p
  obtain ⟨rgt,g⟩ := y.cursor.first_read d
  rw [← events] at rgt
  rw [← first] at rb
  have cap := Nat.add_le_add len (first_limit u)
  rw [← List.length_append] at cap
  cases yes : firstMatches (memory u) l.temp (oneBase start.rip) with
  | false =>
    rw [yes,Bool.false_and] at ra
    have no : hit = false := yes
    rw [no] at lft rgt f g
    exact ⟨_,_,_,cap.trans (by decide),x.then_do lft,y.then_do rgt,f.trans ra,g.trans ra⟩
  | true =>
    rw [yes,Bool.true_and] at ra rb
    have ok : hit = true := yes
    rw [ok] at lft rgt
    obtain ⟨v,w,back,lim,one,two,ef,eg⟩ :=
      Cursor.probe (q := .tail) (hit := answer) h lft.cursor rgt.cursor
        (fun ne => (ne rfl).elim) (by rw [lft.same,ra]) (by rw [rgt.same,rb])
    exact ⟨v,w,(front ++ firstEvents u) ++ back,by rw [List.length_append];exact Nat.add_le_add cap lim,
      (x.then_do lft).then_do one,(y.then_do rgt).then_do two,ef,eg⟩

#print axioms Cursor.compare_result

end Crypto.BlsPairingCheck.X86_64
