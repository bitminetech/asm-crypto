import Proofs.BlsCoreVerifyPoint.RISCVEntry

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}


def launch (base : Addr) (a : CPU) := entered .parse base (cleared a)

theorem Entry.zero_path (p : Entry l msg dst base a) :
    Replay base (start a) (Wrapper.writeEvents false (base + 38#64) l.valid) (cleared a) := by
  obtain ⟨active,pos⟩ := p.regs.enter p.capture
  have dest : writeDest false (start a) = l.valid := active.output
  have run := Wrapper.write_linked (base := base) false (start a) pos (p.image _ p.effect)
    (p.code _ p.effect) (by rw [dest];exact retained_access p.effect.access _ p.output)
  rw [dest,pos] at run
  exact run

theorem Entry.launched (p : Entry l msg dst base a) :
    Landing l msg (stack a) base .parse (launch base a) ∧
      Trail l (stack a) (memory (start a)) (memory (launch base a)) ∧
      (memory (launch base a)).read64 l.valid = 0 := by
  have h := p.clear
  refine ⟨h.active.invoke .parse h.pc,?_⟩
  unfold launch
  rw [invocation_memory base .parse (cleared a)]
  exact ⟨h.trail,h.zero⟩

theorem Entry.begin_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (same : a.reg 2#5 = b.reg 2#5) :
    ∃ events : List (List Access), events.length ≤ 27 ∧
      Replay base a events (launch base a) ∧ Replay base b events (launch base b) := by
  have c := p.clear
  have d := q.clear
  have first := p.zero_path
  have second := q.zero_path
  obtain ⟨log,len,lft,rgt⟩ := Wrapper.capture_paired a b p.regs.pc q.regs.pc same
    (p.image _ (.refl _ _ _)) (q.image _ (.refl _ _ _)) (p.code _ (.refl _ _ _))
    (q.code _ (.refl _ _ _)) p.save q.save
  obtain ⟨e,n,x,y⟩ := invoke_paired .parse _ _ c.pc d.pc
    (p.image _ p.after_clear) (q.image _ q.after_clear) (p.code _ p.after_clear) (q.code _ q.after_clear)
  have count : (Wrapper.writeEvents false (base + 38#64) l.valid).length = 1 := rfl
  exact ⟨_,by rw [List.length_append,len,List.length_append,count];omega,
    lft.append (first.append x),rgt.append (second.append y)⟩

#print axioms Entry.zero_path
#print axioms Entry.launched
#print axioms Entry.begin_pair

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
