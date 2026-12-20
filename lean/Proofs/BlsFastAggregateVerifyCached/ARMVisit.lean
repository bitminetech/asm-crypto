import Proofs.BlsFastAggregateVerifyCached.ARMRound

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Wrapper (hinted)
variable {fast : Bool}

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}

open Crypto.BlsG1Double (onCurve)
open Crypto.BlsCoreVerify.ARM64.Stages (KeySite KeyRun)

variable (h : LoopSite l msg dst base fast a) (r : LoopSite l msg dst base fast b) (same : a.sp = b.sp)

def roundBound : Nat := BlsKeyValidatePoint.ARM64.instructionBound + BlsG1AddAffine.ARM64.stepsBound + 208

theorem Following.at_index (p : Following l msg base fast a keys n tail point c s) :
    (walk l msg base fast a keys).atIndex n point c tail s := by
  cases tail <;> exact p

include h r same in
theorem LoopSite.iteration (keys : KeyTable) :
    Walk.PairedRound (walk l msg base fast a keys) (walk l msg base fast b keys) keys l.table.count (roundBound) := by
  intro n i tail point c d s t curve valid good hits g other
  change LoopTop l msg base fast a keys n (i::tail) point c s at g
  change LoopTop l msg base fast b keys n (i::tail) point d t at other
  by_cases ok : i < l.table.count
  · obtain ⟨e,u,f,len,run,run',lhs,rhs⟩ := g.resolve h r same other ok valid good hits
    cases result : G1.keyValidatePoint (keys i) with
    | error err =>
      have reject : keyRejected keys i = true := by rw [keyRejected,result]
      refine ⟨e,u,f,run,run',by unfold roundBound;omega,?_,?_⟩
      · rw [Walk.after,if_pos ok,result];exact lhs.reject reject
      · rw [Walk.after,if_pos ok,result];exact rhs.reject reject
    | ok q =>
      obtain ⟨tailRun,x,y,count,px,py,fx,fy⟩ := g.combine h r same ok valid good curve result lhs rhs
      refine ⟨e ++ tailRun,x,y,run.append px,run'.append py,?_,?_,?_⟩
      · rw [List.length_append,roundBound];omega
      · rw [Walk.after,if_pos ok,result];exact fx.at_index
      · rw [Walk.after,if_pos ok,result];exact fy.at_index
  · obtain ⟨e,len,m,w⟩ := g.guard_pair h.toWalkAccess r.toWalkAccess other same
    refine ⟨e,guarded s,guarded t,show Journey base s e _ from .wrapper m,
      show Journey base t e _ from .wrapper w,by unfold roundBound;omega,?_,?_⟩
    · rw [Walk.after,if_neg ok];exact g.reject h.entry.inputs.valid.table ok
    · rw [Walk.after,if_neg ok];exact other.reject r.entry.inputs.valid.table ok

def loopBound (l : Layout) := 46 + l.table.indices.length * (roundBound)

include h r same in
theorem LoopSite.visit_pair (fit : l.fits) (more : l.table.indices ≠ [])
    (left : l.table.Encoding keys c (memory a)) (rightTable : l.table.Encoding keys d (memory b))
    (valid : ValidCache l.table.count c) (good : ValidCache l.table.count d)
    (hits : SameHits keys l.table.count l.table.indices c d) :
    ∃ e x y, Journey base a e x ∧ Journey base b e y ∧
      List.length e ≤ loopBound l ∧
      Finished l msg base fast a keys (aggregate keys l.table.count G1.zero 0 l.table.indices)
        (visit keys l.table.count l.table.indices c) x ∧
      Finished l msg base fast b keys (aggregate keys l.table.count G1.zero 0 l.table.indices)
        (visit keys l.table.count l.table.indices d) y := by
  obtain ⟨e,len,m,w⟩ := h.toLaunch.paired r.toLaunch same fit more
  have lhs := h.toLaunch.top (fast := fast) fit more left
  have rhs := r.toLaunch.top (fast := fast) fit more rightTable
  have initial : (walk l msg base fast a keys).atIndex 0 G1.zero c l.table.indices (seeded a) := by
    generalize he : l.table.indices = indices at lhs more ⊢
    cases indices with
    | nil => contradiction
    | cons => exact lhs
  have initial' : (walk l msg base fast b keys).atIndex 0 G1.zero d l.table.indices (seeded b) := by
    generalize he : l.table.indices = indices at rhs more ⊢
    cases indices with
    | nil => contradiction
    | cons => exact rhs
  obtain ⟨k,x,y,p,q,nk,z,z'⟩ := Walk.paired_loop _ _ (h.iteration r same keys)
    l.table.indices 0 G1.zero (.inl rfl) valid good hits initial initial'
  exact ⟨e ++ k,x,y,.append (.wrapper m) p,.append (.wrapper w) q,
    by rw [loopBound,List.length_append,len];exact Nat.add_le_add_left nk _,z,z'⟩

#print axioms Following.at_index
#print axioms LoopSite.iteration
#print axioms LoopSite.visit_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
