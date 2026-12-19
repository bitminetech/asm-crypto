import Proofs.BlsFastVerify.RISCVComplete
import Proofs.BlsFastAggregateVerify.RISCVNestedResume
import Proofs.BlsFastAggregateVerify.RISCVNestedSum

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

open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live Trace)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_inside key_outside key_retained key_resumed
  Allowed Log Scheduled Realized)
open Crypto.BlsKeyValidatePoint.RISCV64 (native_agree_reg)

variable {sc : BorrowScope} {ctx other : Ambient sc} {tick : Nat} {m n m' n' : Machine}
  {x y z x' y' : CPU} {e : Trace} {log : Log}

open Crypto.BlsCoreVerify (wire)
open Crypto.BlsXmd.RISCV64 (Context Plain)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
variable {top : Addr} {c : Context} {g : Grant l.hash c top}

variable {origin origin₁ : CPU}

theorem Setup.prefixed (p : Setup l msg dst base sc g a) (q : Setup l msg dst base sc g b)
    (pub : Same l a b) (inc : Included c.sc sc)
    (left : Platform l msg base top sc a) (right : Platform l msg base top sc b)
    (initial : AccessReady base sc a) (initial' : AccessReady base sc b)
    (held : ∀ p, l.keys.region.Contains p → sc.shared p)
    (ctx other : Ambient sc) (board : ScalarBoard m) (board' : ScalarBoard m')
    (state : StateAgrees m origin) (state' : StateAgrees m' origin₁)
    (front : Realized ctx origin log a) (back : Realized other origin₁ log b) :
    ∃ k s₁ t₁ u v z w, List.length k ≤ log.length + instructionBound (base := base) g a ∧
      Segment ctx 0 m origin k u s₁ z ∧ Segment other 0 m' origin₁ k v t₁ w ∧
      Outcome l a s₁ ∧ Outcome l b t₁ := by
  obtain ⟨e,nf,r,z⟩ := p.entry.begin_pair q.entry pub.sp
  obtain ⟨_,_,va⟩ := p.entry.prefixed initial ctx board state front r
  obtain ⟨_,_,vb⟩ := q.entry.prefixed initial' other board' state' back z
  obtain ⟨f,_,_,_,_,_,_,bound,ra,rb,ha,hb,fa,fb⟩ := p.sum.paired_held q.sum p.entry q.entry
    held held pub.stack_eq pub.keys ctx other (log ++ nativeEvents e).length va.path.live vb.path.live
  obtain ⟨k,_,_,_,_,_,_,limit,i,j,ox,oy⟩ := p.nested_resume_pair q pub inc left right initial initial'
    (va.follow ra fa) (vb.follow rb fb) ha hb
  obtain ⟨tail,len,pa,pb,aa,bb⟩ := close_pair p.entry q.entry ox oy i.fixed j.fixed pub.sp
  obtain ⟨lastA,cpuA,execA⟩ := i.path.advance ((initial.keep (ox.toProgress.effect p.entry).access.perms).realize
    (p.entry.image _ (ox.toProgress.effect p.entry)) pa)
  obtain ⟨lastB,cpuB,execB⟩ := j.path.advance ((initial'.keep (oy.toProgress.effect q.entry).access.perms).realize
    (q.entry.image _ (oy.toProgress.effect q.entry)) pb)
  refine ⟨_,_,_,lastA,lastB,cpuA,cpuB,?_,execA,execB,aa,bb⟩
  rw [List.length_append,nativeEvents,List.length_map,len]
  rw [List.length_append,List.length_append,nativeEvents,List.length_map] at limit
  unfold instructionBound
  omega

#print axioms Setup.prefixed

end Crypto.BlsFastVerify.RISCV64.Stages
