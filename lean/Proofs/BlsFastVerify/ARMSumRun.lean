import Proofs.BlsFastVerify.ARMGate
import Proofs.BlsAggregateKeys.ARMSerial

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

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

def SumSite (_base : Address) (s : State) := BlsAggregateKeys.ARM64.Resources s

abbrev SumTrace (base : Address) := LinkedExecution (BlsAggregateKeys.ARM64.imageAt (base + BitVec.ofInt 64 CallSite.aggregate.delta))

theorem Entry.run_sum (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (pa : SumSite base (launch a)) (pb : SumSite base (launch b))
    (sp : stack a = stack b) (keys : l.keys.keys (memory a) = l.keys.keys (memory b)) :
    ∃ e u v, List.length e ≤ BlsAggregateKeys.ARM64.instructionBound (launch a) ∧
      SumTrace base (launch a) e u ∧ SumTrace base (launch b) e v ∧
      SumDone l msg base a u ∧ SumDone l msg base b v := by
  have publicPair := p.aggregate_pair q sp keys

  obtain ⟨u,v,e,left,right,n,r,t⟩ := BlsAggregateKeys.ARM64.paired_serial pa pb publicPair
  have la : (launch a).pc = (base + BitVec.ofInt 64 CallSite.aggregate.delta) := p.first.landed.pc
  have lb : (launch b).pc = (base + BitVec.ofInt 64 CallSite.aggregate.delta) := q.first.landed.pc
  have ax := linked_retained left
  have bx := linked_retained right
  rw [la] at left
  rw [lb] at right
  exact ⟨e,u,v,n,left,right,p.first.sum_done p r ax,q.first.sum_done q t bx⟩

#print axioms Entry.run_sum

end Crypto.BlsFastVerify.ARM64.Stages
