import Proofs.BlsPairingCheck.X86HeaderTrace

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

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

structure Cursor (start : X86.Cpu) (auth : Authority) (l : Layout) (off i n k : Nat) (s : X86.Cpu) : Prop where
  active : Active start auth l s
  travel : Travel start l s
  pc : s.rip = start.rip + BitVec.ofNat 64 off
  ptrs : Pointers l i n k s

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}

variable {answer : Bool} {f : Fp12} {off next : Nat}

theorem Cursor.advance {j m r : Nat} (h : Cursor start auth l off i n k s)
    (step : Motion start auth l s es t) (pos : t.rip = start.rip + BitVec.ofNat 64 next)
    (p : Pointers l j m r t) : Cursor start auth l next j m r t :=
  ⟨step.active,step.travel h.travel,pos,p⟩

theorem Cursor.before (h : Cursor start auth l site.beginAt i n k s) : Before start auth l i n k site s :=
  ⟨h.active,h.travel,h.pc,h.ptrs⟩

theorem Cursor.common (h : Related start other) (a : Cursor start auth l off i n k s)
    (b : Cursor other rights l off i n k t) :
    s.rip = t.rip ∧ s.regs.get .rsp = t.regs.get .rsp :=
  ⟨by rw [a.pc,b.pc,h.pc],by rw [a.active.top,b.active.top,h.stack]⟩

def finalBound := 3 + (7 + BlsFinalExponentiation.X86_64.traceBound)

theorem Cursor.finish (h : Related start other)
    (a : Cursor start auth l 909 i 0 0 s) (b : Cursor other rights l 909 i 0 0 t)
    (data : FinalData start auth l) (info : FinalData other rights l)
    (p : Scan l answer [] (memory s) f []) (q : Scan l answer [] (memory t) f []) :
    ∃ u z es, es.length ≤ finalBound ∧
      Motion start auth l s es u ∧ Motion other rights l t es z ∧
      Cursor start auth l 943 i 0 0 u ∧ Cursor other rights l 943 i 0 0 z ∧
      values (memory u) l.temp = values (memory z) l.temp ∧
      (values (memory u) l.temp = oneValue ↔ answer = true) ∧
      (values (memory z) l.temp = oneValue ↔ answer = true) := by
  obtain ⟨left,one,pa⟩ := a.active.header a.travel a.pc a.ptrs p
  obtain ⟨right,two,pb⟩ := b.active.header b.travel b.pc b.ptrs q
  obtain ⟨u,z,es,bound,r,m,sameValues,w,v⟩ := Before.exponentiate h one two data info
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

end Crypto.BlsPairingCheck.X86_64
