import Proofs.BlsFastVerify.X86Send

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsFastVerify.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}


def launch  (fast : Bool) (a : Cpu) := dispatch fast .aggregate (cleared a)

theorem Entry.zero_path (p : Entry l msg dst base fast auth a) :
    LinkedReplay (profileWrapperFamily fast base) auth (start a) (Wrapper.writeEvents (base + 32#64) l.valid) (cleared a) := by
  obtain ⟨active,pos⟩ := p.regs.enter p.capture
  have dest : writeDest (start a) = l.valid := active.output
  have run := Wrapper.write_linked (base := base) fast (start a) pos active.live (p.image _ p.effect)
    p.code (by rw [dest];exact p.output)
  rw [dest,pos] at run
  exact run

theorem Entry.can_invoke (p : Entry l msg dst base fast auth a) (site : CallSite)
    (active : Active l msg (stack a) s) (pos : s.rip = base + BitVec.ofNat 64 site.start) :
    CanInvoke fast site auth s := by
  apply LinkAccess.invoke site _ pos active.live p.code
  rw [LinkAccess,active.stack]
  exact p.push

theorem Entry.invoke_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    {site : CallSite} (c : Progress l msg base a s site.start)
    (d : Progress l msg base b t site.start) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ events : List Event, events.length ≤ 6 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s events (dispatch fast site s) ∧ LinkedReplay (profileWrapperFamily fast base) right t events (dispatch fast site t) := by
  obtain ⟨e,x,y,n⟩ := invoke_paired site c.pc d.pc c.active.live d.active.live
    (by rw [c.active.stack,d.active.stack];unfold Stack.body stack;rw [same])
    (p.image _ (c.effect p)) (q.image _ (d.effect q)) p.code q.code
    (p.can_invoke _ c.active c.pc) (q.can_invoke _ d.active d.pc)
  exact ⟨e,n,x,y⟩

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
  obtain ⟨e,x,y,n⟩ := invoke_paired .aggregate c.pc d.pc c.active.live d.active.live
    (by rw [c.active.stack,d.active.stack];unfold Stack.body stack;rw [same])
    (p.image _ p.after_clear) (q.image _ q.after_clear) p.code q.code
    (p.can_invoke _ c.active c.pc) (q.can_invoke _ d.active d.pc)
  have len : (Wrapper.captureEvents base (b.regs.get .rsp)).length = 12 := rfl
  have count : (Wrapper.writeEvents (base + 32#64) l.valid).length = 1 := rfl
  exact ⟨_,by rw [List.length_append,len,List.length_append,count];omega,
    lft.append (first.append x),rgt.append (second.append y)⟩

#print axioms Entry.zero_path
#print axioms Entry.can_invoke
#print axioms Entry.invoke_pair
#print axioms Entry.begin_pair

end Crypto.BlsFastVerify.X86_64.Stages
