import Proofs.BlsCoreVerifyPoint.X86ParseRoute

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

structure Arrived (l : Layout) (msg : Input l.hash l.msg) (fast : Bool) (base : Val)
    (a s : Cpu) (site : CallSite) : Prop where
  landing : Landing l msg (stack a) fast base site s
  trail : Trail l (stack a) (memory (start a)) (memory s)

theorem Progress.arrive (p : Entry l msg dst base fast auth a) (site : CallSite)
    (h : Progress l msg base a s site.start) :
    Arrived l msg fast base a (entered fast site s) site ∧
      Unchanged (memory s) (memory (entered fast site s)) l.work ∧
      Unchanged (memory s) (memory (entered fast site s)) l.out := by
  have landed := h.regs.invoke fast site h.pc (p.targets _)
  obtain ⟨trail,work,out⟩ := h.regs.link fast site p.inputs.space h.pc (p.targets _)
  exact ⟨⟨landed,h.trail.trans trail⟩,work,out⟩

theorem Progress.jump_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (site : CallSite) (h : Progress l msg base a s site.start)
    (j : Progress l msg base b t site.start) (same : (a.regs.get .rsp) = (b.regs.get .rsp)) :
    ∃ e : List Event, e.length ≤ 6 ∧ LinkedReplay (profileWrapperFamily fast base) auth s e (entered fast site s) ∧
      LinkedReplay (profileWrapperFamily fast base) right t e (entered fast site t) := by
  have eq : (stack a).body = (stack b).body := by simp only [stack,Stack.body,same]
  obtain ⟨e,x,y,n⟩ := invoke_paired site h.pc j.pc h.regs.live j.regs.live
    (by rw [h.regs.stack,j.regs.stack,eq]) (p.image _ (h.effect p)) (q.image _ (j.effect q))
    p.code q.code (p.can_invoke _ h.regs h.pc) (q.can_invoke _ j.regs j.pc)
  exact ⟨e,n,x,y⟩

#print axioms Progress.arrive
#print axioms Progress.jump_pair

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
