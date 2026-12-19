import Proofs.BlsPairingCheck.RISCVHeaderTrace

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
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

structure Cursor (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) (off i n k : Nat) (s : Crypto.RISCV64.CPU) : Prop where
  active : Active start sc l s
  travel : Travel start l s
  pc : s.pc = start.pc + BitVec.ofNat 64 off
  ptrs : Pointers l i n k s
  permissions : ∀ p, s.mem.perm p = start.mem.perm p
variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}

variable {answer : Bool} {f : Fp12} {off next : Nat}

theorem Cursor.advance {j m r : Nat} (h : Cursor start sc l off i n k s)
    (step : Motion start sc l s es t) (pos : t.pc = start.pc + BitVec.ofNat 64 next)
    (p : Pointers l j m r t) : Cursor start sc l next j m r t :=
  ⟨step.active,step.travel h.travel,pos,p,fun q => (step.path.permissions q).trans (h.permissions q)⟩

theorem Cursor.before (h : Cursor start sc l site.beginAt i n k s) : Before start sc l i n k site s :=
  ⟨h.active,h.travel,h.pc,h.ptrs⟩

theorem Cursor.common (h : Related start other) (a : Cursor start sc l off i n k s)
    (b : Cursor other rc l off i n k t) :
    s.pc = t.pc ∧ s.reg 2 = t.reg 2 :=
  ⟨by rw [a.pc,b.pc,h.pc],by rw [a.active.top,b.active.top,h.stack]⟩

def finalBound := 3 + (7 + BlsFinalExponentiation.RISCV64.stepBound)

theorem Cursor.finish (h : Related start other)
    (a : Cursor start sc l 298 i 0 0 s) (b : Cursor other rc l 298 i 0 0 t)
    (data : FinalData start sc l) (info : FinalData other rc l)
    (p : Scan l answer [] (memory s) f []) (q : Scan l answer [] (memory t) f []) :
    ∃ u z es, es.length ≤ finalBound ∧
      Motion start sc l s es u ∧ Motion other rc l t es z ∧
      Cursor start sc l 322 i 0 0 u ∧ Cursor other rc l 322 i 0 0 z ∧
      values (memory u) l.temp = values (memory z) l.temp ∧
      (values (memory u) l.temp = oneValue ↔ answer = true) ∧
      (values (memory z) l.temp = oneValue ↔ answer = true) := by
  obtain ⟨left,one,pa⟩ := a.active.header a.travel a.pc a.ptrs p
  obtain ⟨right,two,pb⟩ := b.active.header b.travel b.pc b.ptrs q
  obtain ⟨u,z,es,bound,r,m,sameValues,w,v⟩ := Before.exponentiate h one two data info
    (fun j => (left.path.permissions j).trans (a.permissions j)) (fun j => (right.path.permissions j).trans (b.permissions j))
    pa pb
  have same := Cursor.common h a b
  have eq := length_public a.ptrs b.ptrs same.1
  have st := left.append r.toMotion
  have tu := right.append m.toMotion
  rw [← eq] at tu
  exact ⟨u,z,_,by rw [List.length_append];exact Nat.add_le_add (length_limit s) bound,
    st,tu,a.advance st r.pc r.ptrs,b.advance tu m.pc m.ptrs,sameValues,w,v⟩

#print axioms Cursor.advance
#print axioms Cursor.before
#print axioms Cursor.common
#print axioms Cursor.finish

end Crypto.BlsPairingCheck.RISCV64
