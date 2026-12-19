import Proofs.BlsFastVerify.ARMAggregate
import Proofs.BlsFastVerify.ARMTransition
import Proofs.BlsFastVerify.ARMCompressSite

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Arm64 (State)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : State} {base : Address} {k : Stack}

set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

theorem Sent.sum_done (h : Sent l msg base a (cleared a) s .aggregate)
    (p : Entry l msg dst base a) (r : BlsAggregateKeys.ARM64.Result s t)
    (access : Retained (memory s) (memory t)) :
    SumDone l msg base a t := by
  have entry := h.landed.sum_entry (h.data p)
  have child := entry.child r access
  have fit : 3168 ≤ (stack a).depth := by
    change 3168 ≤ 3968
    decide
  obtain ⟨active,pos,temp⟩ := entry.returned r
  exact ⟨⟨active,pos,h.trail.trans (child.trail p.inputs fit (point_inside _))⟩,temp,
    child.zero p.inputs fit ((BlsPairingCheck.keep_word h.outSame p.inputs.valid.out).trans p.clear.zero),
    (entry.result r).initial p.inputs (h.effect p)⟩

theorem Entry.aggregate_pair (p : Entry l msg dst base a)
    (q : Entry l msg dst base b) (sp : stack a = stack b)
    (keys : l.keys.keys (memory a) = l.keys.keys (memory b)) :
    BlsAggregateKeys.ARM64.Public (launch a) (launch b) := by
  have left := p.first.landed.sum_entry (p.first.data p)
  have right := q.first.landed.sum_entry (q.first.data q)
  rw [← sp] at right
  exact left.publicPair right ((p.inputs.keys_eq (p.first.effect p)).trans
    (keys.trans (q.inputs.keys_eq (q.first.effect q)).symm))

#print axioms Sent.sum_done
#print axioms Entry.aggregate_pair

end Crypto.BlsFastVerify.ARM64.Stages
