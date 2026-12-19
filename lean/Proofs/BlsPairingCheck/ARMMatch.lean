import Proofs.BlsPairingCheck.ARMCompareEnd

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
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {answer : Bool}

theorem Cursor.compare_result (h : Related start other) (a : Cursor start l 540 i n k s) (b : Cursor other l 540 i n k t)
    (ls : OneData start l) (rs : OneData other l)
    (same : values (memory s) l.temp = values (memory t) l.temp)
    (result : values (memory s) l.temp = oneValue ↔ answer = true) :
    ∃ u z es, es.length ≤ 392 ∧
      Across start l i n k 1048 s es u ∧ Across other l i n k 1048 t es z ∧
      zeroFlag u = answer ∧ zeroFlag z = answer := by
  obtain ⟨u,z,front,len,x,y,r,m⟩ := Cursor.differences h a b ls rs
  have left := (x.cursor.one_access ls).1
  have right := (y.cursor.one_access rs).1
  have eq : values (memory u) l.temp = values (memory z) l.temp := by rw [x.same,y.same,same]
  have first := left.same_first right eq
  have ra := left.matches i (answer := answer) (by rw [x.same];exact result)
  have rb := right.matches i (answer := answer) (by rw [← eq,x.same];exact result)
  let hit := firstMatches (memory u) l.temp (oneBase start.pc)
  have p : (u.readReg64 .x15 == 0#64) = hit := by rw [r.value];rfl
  have d : (z.readReg64 .x15 == 0#64) = hit := by rw [m.value];exact first.symm
  have events := Cursor.first_public h x.cursor y.cursor p d
  obtain ⟨lft,f⟩ := x.cursor.first_read p
  obtain ⟨rgt,g⟩ := y.cursor.first_read d
  rw [← events] at rgt
  rw [← first] at rb
  have cap := Nat.add_le_add len (first_limit u)
  rw [← List.length_append] at cap
  cases yes : firstMatches (memory u) l.temp (oneBase start.pc) with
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

end Crypto.BlsPairingCheck.ARM64
