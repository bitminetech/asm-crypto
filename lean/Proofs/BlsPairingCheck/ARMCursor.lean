import Proofs.BlsPairingCheck.ARMHeaderTrace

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

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

structure Cursor (start : Arm64.State) (l : Layout) (off i n k : Nat) (s : Arm64.State) : Prop where
  active : Active start l s
  travel : Travel start l s
  pc : s.pc = start.pc + BitVec.ofNat 64 off
  ptrs : Pointers l i n k s

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}

variable {answer : Bool} {f : Fp12} {off next : Nat}

theorem Cursor.advance {j m r : Nat} (h : Cursor start l off i n k s)
    (step : Motion start l s es t) (pos : t.pc = start.pc + BitVec.ofNat 64 next)
    (p : Pointers l j m r t) : Cursor start l next j m r t :=
  ⟨step.active,step.travel h.travel,pos,p⟩

theorem Cursor.before (h : Cursor start l site.beginAt i n k s) : Before start l i n k site s :=
  ⟨h.active,h.travel,h.pc,h.ptrs⟩

theorem Cursor.common (h : Related start other) (a : Cursor start l off i n k s)
    (b : Cursor other l off i n k t) :
    s.pc = t.pc ∧ s.sp = t.sp :=
  ⟨by rw [a.pc,b.pc,h.pc],by rw [a.active.top,b.active.top,h.stack]⟩

def finalBound := 3 + (7 + BlsFinalExponentiation.ARM64.stepBound)

theorem Cursor.finish (h : Related start other)
    (a : Cursor start l 516 i 0 0 s) (b : Cursor other l 516 i 0 0 t)
    (data : FinalData start l) (info : FinalData other l)
    (p : Scan l answer [] (memory s) f []) (q : Scan l answer [] (memory t) f []) :
    ∃ u z es, es.length ≤ finalBound ∧
      Motion start l s es u ∧ Motion other l t es z ∧
      Cursor start l 540 i 0 0 u ∧ Cursor other l 540 i 0 0 z ∧
      values (memory u) l.temp = values (memory z) l.temp ∧
      (values (memory u) l.temp = oneValue ↔ answer = true) ∧
      (values (memory z) l.temp = oneValue ↔ answer = true) := by
  obtain ⟨left,one,pa⟩ := a.active.header a.travel a.pc a.ptrs p
  obtain ⟨right,two,pb⟩ := b.active.header b.travel b.pc b.ptrs q
  obtain ⟨u,z,es,bound,r,m,sameValues,w,v⟩ := Before.exponentiate h one two data info
    pa pb
  have same := Cursor.common h a b
  have eq := length_public a.active b.active a.ptrs b.ptrs same.1 same.2
  have st := left.append r.toMotion
  have tu := right.append m.toMotion
  rw [← eq] at tu
  exact ⟨u,z,_,by rw [List.length_append];exact Nat.add_le_add (length_limit s) bound,
    st,tu,a.advance st r.pc r.ptrs,b.advance tu m.pc m.ptrs,sameValues,w,v⟩

#print axioms Cursor.advance
#print axioms Cursor.before
#print axioms Cursor.common
#print axioms Cursor.finish

end Crypto.BlsPairingCheck.ARM64
