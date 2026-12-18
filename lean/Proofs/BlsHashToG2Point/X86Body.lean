import Proofs.BlsHashToG2Point.X86Prefix

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open Crypto.Baseline
open X86
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64 (platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.X86_64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.BlsG2Double.X86_64 (hasADX FeatureProfile)
variable [FeatureProfile]
open Crypto.X86_64 (DataByte)
open Crypto.BlsXmd.X86_64 (rd wr record)
open Crypto.X86_64.SHA (stablePlatform)

variable {l : Layout} {base top : BitVec 64} {auth : Authority} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : Cpu} {e f : List Event}


inductive Body (base : BitVec 64) (auth : Authority) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) :
    Cpu → List Event → Cpu → Prop where
  | run {a s t u e f j}
      (prefixRun : Path l base top auth a e s) (started : HashStart base g msg dst a s)
      (expand : Expanded g s t f)
      (suffixRun : Path l base top auth t j u) (done : Epilogue l base top t u) :
      Body base auth g msg dst a ((e ++ f) ++ j) u

omit [FeatureProfile] in
theorem HashStart.resume (h : HashStart base g msg dst a s) (r : Expanded g s t e) :
    Cursor l base top t .field0 t :=
  after_expansion r h.prepared.setup.stack h.prepared.work h.prepared.point h.prepared.link

theorem Initial.continueWith (p : Initial base auth g msg dst a) (h : HashStart base g msg dst a s) (r : Expanded g s t e) :
    Supply l base top auth t :=
  p.supply t (Footprint.join (save := 56) (d := 2752) p.inputs.room p.topEq h.frame (expansion_frame r p.hashFrame))

theorem body_pair (p : Initial base auth g msg dst a) (q : Initial base auth g msg dst b) :
    ∃ u v e, List.length e ≤ 21 + g.plan.workerCost + suffixBound ∧
      Body base auth g msg dst a e u ∧ Body base auth g msg dst b e v := by
  obtain ⟨s,t,e,n,x,y,i,j⟩ := prefix_pair p q
  obtain ⟨u,v,f,k,r,z⟩ := g.expand p.msgGrant p.dstGrant i.prepared.setup j.prepared.setup
    i.prepared.code j.prepared.code (i.prepared.link.trans j.prepared.link.symm)
  obtain ⟨a',b',log,m,fst,snd,left,right⟩ := suffix_pair
    (p.continueWith i r) (q.continueWith j z) (i.resume r) (j.resume z)
  refine ⟨a',b',(e ++ f) ++ log,?_,.run x i r fst left,.run y j z snd right⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n k) m

#print axioms HashStart.resume
#print axioms Initial.continueWith
#print axioms body_pair

end Crypto.BlsHashToG2Point.X86_64.Stages
