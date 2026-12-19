import Proofs.BlsFastVerify.RISCVAfter

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.RISCV64 (CPU Addr)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

def routed (_base : Addr) (s : CPU) := execute rootCheck s

structure Decision (l : Layout) (msg : Input l.hash l.msg) (base : Addr)
    (a s : CPU) : Prop where
  same : memory (routed base s) = memory s
  result : if s.reg 10#5 = 0 then AtCompression l msg base a (routed base s)
    else Finished l msg base a (routed base s)

theorem Decision.encode (r : Decision l msg base a s) (h : SumDone l msg base a s)
    (p : Entry l msg dst base a) (ok : s.reg 10#5 = 0) :
    ToEncode l msg base a (routed base s) (dispatch base .compress (routed base s)) := by
  have c := r.result
  rw [if_pos ok] at c
  exact h.toEncode p ok r.same (c.send p)

theorem SumDone.decisions (h : SumDone l msg base a s) (g : SumDone l msg base b t)
    (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (keys : l.keys.keys (memory a) = l.keys.keys (memory b)) :
    ∃ e : List (List Access), e.length ≤ 2 ∧ Replay base s e (routed base s) ∧
      Replay base t e (routed base t) ∧ s.reg 10#5 = t.reg 10#5 ∧
      Decision l msg base a s ∧ Decision l msg base b t := by
  have status : s.reg 10#5 = t.reg 10#5 :=
    h.result.status.trans ((congrArg BlsAggregateKeys.status keys).trans g.result.status.symm)
  have ia := p.image _ (h.toProgress.effect p)
  have ib := q.image _ (g.toProgress.effect q)

  have left := status_replay s h.pc ia (p.code _ (h.toProgress.effect p))
  have other := status_replay t g.pc ib (q.code _ (g.toProgress.effect q))
  have x := route_status s
  have y := route_status t
  exact ⟨_,by change 1 ≤ 2; decide,left,other,status,⟨x.memory,h.route x⟩,
    ⟨y.memory,g.route y⟩⟩

#print axioms Decision.encode
#print axioms SumDone.decisions

end Crypto.BlsFastVerify.RISCV64.Stages
