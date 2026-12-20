import Proofs.BlsFastAggregateVerifyCached.ARMJourney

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
  (g : LoopTop l msg base fast a keys n (i::tail) point c s) (other : LoopTop l msg base fast b keys n (i::tail) point d t)
  (ok : i < l.table.count) (valid : ValidCache l.table.count c) (good : ValidCache l.table.count d)
  (hits : SameHits keys l.table.count (i::tail) c d)
  (curve : onCurve point) (accepted : G1.keyValidatePoint (keys i) = .ok q)

include h r same g other ok valid good hits in
theorem LoopTop.resolve :
    ∃ e u f, List.length e ≤ BlsKeyValidatePoint.ARM64.instructionBound + 160 ∧
      Journey base s e u ∧ Journey base t e f ∧
      Resolved l msg base fast a n i (i::tail).length keys c point u ∧ Resolved l msg base fast b n i (i::tail).length keys d point f := by
  have hi : l.table.reads i := ⟨Table.member_of_drop g.progress,ok⟩
  obtain ⟨x,y,e,len,head,head',lhs,rhs⟩ :=
    g.probe_pair h.toCompareAccess ok r.toCompareAccess other same hits
  have matchKey := (hits i List.mem_cons_self ok).2
  by_cases warm : (c i).hit (keys i)
  · obtain ⟨u,f,k,nk,m,m',z,z'⟩ :=
      lhs.hit_pair h.toCompareAccess g ok warm valid r.toCompareAccess other rhs (matchKey.mp warm) good same
    refine ⟨e ++ k,u,f,?_,.append (.wrapper head) (.wrapper m),
      .append (.wrapper head') (.wrapper m'),z,z'⟩
    rw [List.length_append]
    omega
  have cold := mt matchKey.mpr warm
  obtain ⟨args,na,call,call',start,start'⟩ :=
    lhs.miss_pair h.toCompareAccess g ok warm r.toCompareAccess other rhs cold same
  obtain ⟨run,u,f,nu,v,v',found,found'⟩ := start.pair h.entry.inputs r.entry.inputs start' hi same
    (h.validation hi start) (r.validation hi start')
  obtain ⟨out,out',write,nw,w,w',z,z'⟩ :=
    found.write_pair h.toWriteAccess hi warm r.toWriteAccess found' cold valid good same
  refine ⟨_,out,out',?_,
    .append (.wrapper head) (.append (.wrapper call) (.append (.validate v) (.wrapper w))),
    .append (.wrapper head') (.append (.wrapper call') (.append (.validate v') (.wrapper w'))),z,z'⟩
  simp only [List.length_append]
  omega

include h r same g ok valid good curve accepted in
theorem LoopTop.combine {x y : State} (lhs : Resolved l msg base fast a n i (i::tail).length keys c point x) (rhs : Resolved l msg base fast b n i (i::tail).length keys d point y) :
    ∃ e u f, List.length e ≤ BlsG1AddAffine.ARM64.stepsBound + 48 ∧
      Journey base x e u ∧ Journey base y e f ∧
      Following l msg base fast a keys (n+1) tail (G1.add point q) (updated keys c i) u ∧ Following l msg base fast b keys (n+1) tail (G1.add point q) (updated keys d i) f := by
  have hi : l.table.reads i := ⟨Table.member_of_drop g.progress,ok⟩
  obtain ⟨args,na,call,call',start,start'⟩ :=
    lhs.add_pair h.toCompareAccess ok accepted valid r.toCompareAccess rhs good same
  obtain ⟨e,u,f,ne,v,v',found,found'⟩ := start.joint h r same curve accepted start' hi
  obtain ⟨m,nm,mp,mp',moved,moved'⟩ := found.move_pair h.toShiftAccess h.entry.inputs
    r.toShiftAccess r.entry.inputs found' same
  have length : n+1+tail.length = l.table.indices.length := by
    have := g.length
    rw [List.length_cons] at this
    omega
  obtain ⟨k,nk,p,p',out,out'⟩ := moved.pair h.toShiftAccess (Table.drop_next g.progress)
    length r.toShiftAccess moved' same
  refine ⟨_,_,_,?_,
    .append (.wrapper call) (.append v (.append (.wrapper mp) (.wrapper p))),
    .append (.wrapper call') (.append v' (.append (.wrapper mp') (.wrapper p'))),out,out'⟩
  simp only [List.length_append]
  omega

#print axioms LoopTop.resolve
#print axioms LoopTop.combine

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
