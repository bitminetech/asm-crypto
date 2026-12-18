import Proofs.BlsHashToG2Point.X86Launch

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


theorem prefix_pair (p : Initial base auth g msg dst a) (q : Initial base auth g msg dst b) :
    ∃ s t e, List.length e ≤ 21 ∧ Path l base top auth a e s ∧ Path l base top auth b e t ∧
      HashStart base g msg dst a s ∧ HashStart base g msg dst b t := by
  obtain ⟨e,n,x,y⟩ := capture_pair p q
  obtain ⟨f,k,z,d⟩ := header_pair p q p.capture q.capture
  have l := p.calling
  have r := q.calling
  have i := l.ready
  have j := r.ready
  obtain ⟨log,p1,q1,h⟩ := invoke_paired .xmd l.pc r.pc i.live j.live
    (l.stack.trans r.stack.symm) i.loaded j.loaded i.code j.code (l.invoke p) (r.invoke q)
  refine ⟨_,_,(e ++ f) ++ log,?_,.append (.append x z) (.wrapper i p1),
    .append (.append y d) (.wrapper j q1),p.start l p1,q.start r q1⟩
  rw [List.length_append,List.length_append]
  omega

#print axioms prefix_pair

end Crypto.BlsHashToG2Point.X86_64.Stages
