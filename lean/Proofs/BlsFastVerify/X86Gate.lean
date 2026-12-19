import Proofs.BlsFastVerify.X86After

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

def routed (_base : Val) (s : Cpu) := execute rootCheck s

structure Decision (l : Layout) (msg : Input l.hash l.msg) (base : Val)
    (a s : Cpu) : Prop where
  same : memory (routed base s) = memory s
  result : if s.regs.get .rax = 0 then AtCompression l msg base a (routed base s)
    else Finished l msg base a (routed base s)

theorem Decision.encode (r : Decision l msg base a s) (h : SumDone l msg base a s)
    (p : Entry l msg dst base fast auth a) (ok : s.regs.get .rax = 0) :
    ToEncode l msg base fast a (routed base s) (dispatch fast .compress (routed base s)) := by
  have c := r.result
  rw [if_pos ok] at c
  exact h.toEncode p ok r.same (c.send p)

theorem SumDone.decisions (h : SumDone l msg base a s) (g : SumDone l msg base b t)
    (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (keys : l.keys.keys (memory a) = l.keys.keys (memory b)) :
    ∃ e : List (Event), e.length ≤ 2 ∧ LinkedReplay (profileWrapperFamily fast base) auth s e (routed base s) ∧
      LinkedReplay (profileWrapperFamily fast base) right t e (routed base t) ∧ s.regs.get .rax = t.regs.get .rax ∧
      Decision l msg base a s ∧ Decision l msg base b t := by
  have status : s.regs.get .rax = t.regs.get .rax :=
    h.result.status.trans ((congrArg BlsAggregateKeys.status keys).trans g.result.status.symm)
  have ia := p.image _ (h.toProgress.effect p)
  have ib := q.image _ (g.toProgress.effect q)

  obtain ⟨e,left,other,x,y,n⟩ := status_paired fast s t h.pc g.pc h.active.live g.active.live
    ia ib p.code q.code p.failed
  exact ⟨e,n.le,left,other,status,⟨congrArg byteView x.memory,h.route x⟩,
    ⟨congrArg byteView y.memory,g.route y⟩⟩

#print axioms Decision.encode
#print axioms SumDone.decisions

end Crypto.BlsFastVerify.X86_64.Stages
