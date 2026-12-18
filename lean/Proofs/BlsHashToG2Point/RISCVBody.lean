import Proofs.BlsHashToG2Point.RISCVPrefix

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.RISCV64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.Poly1305.RISCV64 (reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

variable {l : Layout} {base top : BitVec 64} {sc : BorrowScope} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : CPU} {e f : List (List Access)}


inductive Body (base : BitVec 64) (sc : BorrowScope) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) :
    CPU → List (List Access) → CPU → Prop where
  | run {a s t u e f j}
      (prefixRun : Path l base top sc a e s) (started : HashStart base g msg dst a s)
      (expand : Expanded g s t f)
      (suffixRun : Path l base top sc t j u) (done : Epilogue l base top t u) :
      Body base sc g msg dst a ((e ++ f) ++ j) u

theorem HashStart.resume (h : HashStart base g msg dst a s) (r : Expanded g s t e) :
    Cursor l base top t .field0 t :=
  after_expansion r h.prepared.setup.stack h.prepared.work h.prepared.point h.prepared.link

theorem Initial.continueWith (p : Initial base sc g msg dst a) (h : HashStart base g msg dst a s) (r : Expanded g s t e) :
    Supply l base top sc t :=
  p.supply t (Footprint.join (save := 112) (d := 2976) p.inputs.room p.topEq h.frame (expansion_frame r p.hashFrame))

theorem body_pair (p : Initial base sc g msg dst a) (q : Initial base sc g msg dst b) (ram : CofactorSpace l base top sc) :
    ∃ u v e, List.length e ≤ 31 + g.plan.workerCost + suffixBound ∧
      Body base sc g msg dst a e u ∧ Body base sc g msg dst b e v := by
  obtain ⟨s,t,e,n,x,y,i,j⟩ := prefix_pair p q
  obtain ⟨u,v,f,k,r,z⟩ := g.expand p.msgGrant p.dstGrant i.prepared.setup j.prepared.setup
    i.prepared.code j.prepared.code (i.prepared.link.trans j.prepared.link.symm)
  obtain ⟨a',b',log,m,fst,snd,left,right⟩ := suffix_pair
    (p.continueWith i r) (q.continueWith j z) ram (i.resume r) (j.resume z)
  refine ⟨a',b',(e ++ f) ++ log,?_,.run x i r fst left,.run y j z snd right⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n k) m

#print axioms HashStart.resume
#print axioms Initial.continueWith
#print axioms body_pair

end Crypto.BlsHashToG2Point.RISCV64.Stages
