import Proofs.BlsFastVerify.X86Journey

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open X86
open Crypto.X86_64 (byteView)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : Cpu} {base : Val} {k : Stack} {fast : Bool}

open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Authority)
variable {auth right : Authority}

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

open Crypto.BlsCoreVerify (wire)
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}

theorem Setup.core_pair (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b) (pub : Same l a b)
    (c : AtCore l msg base a s) (d : AtCore l msg base b t) :
    ∃ e u v, List.length e ≤ BlsCoreVerify.X86_64.Stages.instructionBound (l := l.core (stack a)) g + 6 ∧
      Journey base auth g msg dst s e u ∧ Journey base auth g msg dst t e v ∧
      Finished l msg base a u ∧ Finished l msg base b v := by
  obtain ⟨e,n,r,z⟩ := p.entry.invoke_pair q.entry (site := .core) c.toProgress d.toProgress pub.sp
  have h := c.send p.entry
  have j := d.send q.entry
  have left := h.landed.worker_setup p.entry (h.effect p.entry) (p.worker h.landed (h.effect p.entry))
  have other := j.landed.worker_setup q.entry (j.effect q.entry) (q.worker j.landed (j.effect q.entry))
  have same := h.worker_same j p.entry q.entry c d pub.stack_eq pub.keys pub.sig
  rw [← pub.stack_eq] at other
  obtain ⟨f,x,y,k,i,i',ox,oy⟩ := left.serial other same
  rw [pub.stack_eq] at oy
  refine ⟨e ++ f,x,y,?_,.append (.wrapper r) (.core (stack a) left.entry i),
    .append (.wrapper z) (.core (stack a) other.entry i'),h.finished p.entry c ox,j.finished q.entry d oy⟩
  rw [List.length_append];omega

theorem Setup.resume_pair (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b) (pub : Same l a b)
    (h : SumDone l msg base a s) (j : SumDone l msg base b t) :
    ∃ e u v, List.length e ≤ BlsCoreVerify.X86_64.Stages.instructionBound (l := l.core (stack a)) g + encodeLimit hasADX + 14 ∧
      Journey base auth g msg dst s e u ∧ Journey base auth g msg dst t e v ∧
      Finished l msg base a u ∧ Finished l msg base b v := by
  obtain ⟨e,n,r,z,eq,left,other⟩ := h.decisions j p.entry q.entry pub.keys
  have c := left.result
  have d := other.result
  by_cases ok : s.regs.get .rax = 0
  · have ok' := eq.symm.trans ok
    rw [if_pos ok] at c
    rw [if_pos ok'] at d
    obtain ⟨f,m,i,i'⟩ := p.entry.invoke_pair q.entry (site := .compress) c.toProgress d.toProgress pub.sp
    have a1 := left.encode h p.entry ok
    have b1 := other.encode j q.entry ok'
    obtain ⟨k,x,y,bound,rx,ry,cx,cy⟩ := a1.run_pair b1 p.entry q.entry
      (p.encode a1.sent.landed (a1.sent.effect p.entry))
      (q.encode b1.sent.landed (b1.sent.effect q.entry)) pub.stack_eq
    obtain ⟨g,u,v,limit,sa,sb,ux,vy⟩ := p.core_pair q pub cx cy
    refine ⟨e ++ f ++ k ++ g,u,v,?_,
      .append (.append (.wrapper (r.append i)) (.encode (p.encode a1.sent.landed (a1.sent.effect p.entry)) rx)) sa,
      .append (.append (.wrapper (z.append i')) (.encode (q.encode b1.sent.landed (b1.sent.effect q.entry)) ry)) sb,ux,vy⟩
    simp only [List.length_append];omega
  · have bad : t.regs.get .rax ≠ 0 := fun h => ok (eq.trans h)
    rw [if_neg ok] at c
    rw [if_neg bad] at d
    exact ⟨e,_,_,by omega,.wrapper r,.wrapper z,c,d⟩

theorem Setup.serial (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b) (pub : Same l a b) :
    ∃ e u v, List.length e ≤ instructionBound g a ∧
      Journey base auth g msg dst a e u ∧ Journey base auth g msg dst b e v ∧
      Outcome l a u ∧ Outcome l b v := by
  obtain ⟨e,n,r,z⟩ := p.entry.begin_pair q.entry pub.sp
  obtain ⟨f,x,y,k,i,i',ox,oy⟩ := p.entry.run_sum q.entry p.sum q.sum pub.stack_eq pub.keys
  obtain ⟨j,u,v,m,sa,sb,ux,vy⟩ := p.resume_pair q pub ox oy
  have left : Journey base auth g msg dst a (e ++ f ++ j) u :=
    .append (.append (.wrapper r) (.aggregate i)) sa
  have other : Journey base auth g msg dst b (e ++ f ++ j) v :=
    .append (.append (.wrapper z) (.aggregate i')) sb
  obtain ⟨w,d,ra,rb,oa,ob⟩ := close_pair p.entry q.entry ux vy pub.sp
  refine ⟨e ++ f ++ j ++ w,_,_,?_,left.append (.wrapper ra),other.append (.wrapper rb),oa,ob⟩
  simp only [List.length_append,instructionBound]
  omega

#print axioms Setup.core_pair
#print axioms Setup.resume_pair
#print axioms Setup.serial

end Crypto.BlsFastVerify.X86_64.Stages
