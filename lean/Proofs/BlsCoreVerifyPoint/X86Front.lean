import Proofs.BlsCoreVerifyPoint.X86Entry

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}


def launch  (fast : Bool) (a : Cpu) := entered fast .parse (cleared a)

theorem Entry.zero_path (p : Entry l msg dst base fast auth a) :
    LinkedReplay (profileWrapperFamily fast base) auth (start a) (Wrapper.writeEvents false (base + 29#64) l.valid) (cleared a) := by
  obtain ⟨active,pos⟩ := p.regs.enter p.capture
  have dest : writeDest false (start a) = l.valid := active.output
  have run := Wrapper.write_linked (base := base) fast false (start a) pos active.live (p.image _ p.effect)
    p.code (by rw [dest];exact p.output)
  rw [dest,pos] at run
  exact run

theorem Entry.can_invoke (p : Entry l msg dst base fast auth a) (site : CallSite)
    (active : Active l msg (stack a) s) (pos : s.rip = base + BitVec.ofNat 64 site.start) :
    CanInvoke fast site auth s := by
  apply LinkAccess.invoke site _ pos active.live p.code
  rw [LinkAccess,active.stack]
  exact p.push

theorem Entry.launched (p : Entry l msg dst base fast auth a) :
    Landing l msg (stack a) fast base .parse (launch fast a) ∧
      Trail l (stack a) (memory (start a)) (memory (launch fast a)) ∧
      (memory (launch fast a)).read64 l.valid = 0 := by
  have h := p.clear
  refine ⟨h.active.invoke fast .parse h.pc (p.targets _),?_⟩
  obtain ⟨trail,_,out⟩ := h.active.link fast .parse p.inputs.space h.pc (p.targets _)
  exact ⟨h.trail.trans trail,(BlsPairingCheck.keep_word out p.inputs.space.layout.out).trans h.zero⟩

theorem Entry.begin_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ events : List Event, events.length ≤ 19 ∧
      LinkedReplay (profileWrapperFamily fast base) auth a events (launch fast a) ∧ LinkedReplay (profileWrapperFamily fast base) right b events (launch fast b) := by
  have c := p.clear
  have d := q.clear
  have first := p.zero_path
  have second := q.zero_path
  have lft := Wrapper.capture_linked p.regs.pc p.regs.live (p.image a (.refl _ _ _)) p.code
    (Wrapper.capture_grants auth a p.regs.live p.save)
  have rgt := Wrapper.capture_linked q.regs.pc q.regs.live (q.image b (.refl _ _ _)) q.code
    (Wrapper.capture_grants right b q.regs.live q.save)
  rw [same] at lft
  obtain ⟨e,x,y,n⟩ := invoke_paired .parse c.pc d.pc c.active.live d.active.live
    (by rw [c.active.stack,d.active.stack];unfold Stack.body stack;rw [same])
    (p.image _ p.after_clear) (q.image _ q.after_clear) p.code q.code
    (p.can_invoke _ c.active c.pc) (q.can_invoke _ d.active d.pc)
  have len : (Wrapper.captureEvents base (b.regs.get .rsp)).length = 12 := rfl
  have count : (Wrapper.writeEvents false (base + 29#64) l.valid).length = 1 := rfl
  exact ⟨_,by rw [List.length_append,len,List.length_append,count];omega,
    lft.append (first.append x),rgt.append (second.append y)⟩

#print axioms Entry.zero_path
#print axioms Entry.can_invoke
#print axioms Entry.launched
#print axioms Entry.begin_pair

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
