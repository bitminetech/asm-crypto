import Proofs.BlsFastVerify.X86Gate
import Proofs.BlsAggregateKeys.X86Serial
import Proofs.BlsSkToPk.X86Compress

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

structure SumSite (base : Val) (fast : Bool) (auth : Authority) (s : Cpu) : Prop where
  resources : BlsAggregateKeys.X86_64.Resources fast (CallSite.aggregate.target fast base) s auth
  addition : BlsAggregateKeys.X86_64.AdditionImage fast (BlsAggregateKeys.X86_64.addBase (CallSite.aggregate.target fast base)) s

def SumSite.session (z : SumSite base fast auth s) : BlsAggregateKeys.X86_64.Session fast (CallSite.aggregate.target fast base) :=
  ⟨s,auth,z.resources⟩

abbrev SumTrace (base : Val) (fast : Bool) (auth : Authority) :=
  LinkedReplay (BlsAggregateKeys.X86_64.family fast (CallSite.aggregate.target fast base)) auth

open Crypto.BlsSkToPk.X86_64 (widen)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

theorem Entry.run_sum (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast auth b)
    (pa : SumSite base fast auth (launch fast a)) (pb : SumSite base fast auth (launch fast b))
    (sp : stack a = stack b) (keys : l.keys.keys (memory a) = l.keys.keys (memory b)) :
    ∃ e u v, List.length e ≤ BlsAggregateKeys.X86_64.instructionBound fast (launch fast a) ∧
      SumTrace base fast auth (launch fast a) e u ∧ SumTrace base fast auth (launch fast b) e v ∧
      SumDone l msg base a u ∧ SumDone l msg base b v := by
  have publicPair := p.aggregate_pair q sp keys

  obtain ⟨e,u,v,left,right,n,r,t⟩ := BlsAggregateKeys.X86_64.paired_serial (s := pa.session) (t := pb.session)
    pa.addition pb.addition publicPair
  exact ⟨e,u,v,n,widen left (fun _ z => z.1) (fun _ z => z.1) (fun _ z => z.1),
    widen right (fun _ z => z.1) (fun _ z => z.1) (fun _ z => z.1),
    p.first.sum_done p r (byte_retained _ _),q.first.sum_done q t (byte_retained _ _)⟩

#print axioms Entry.run_sum

end Crypto.BlsFastVerify.X86_64.Stages
