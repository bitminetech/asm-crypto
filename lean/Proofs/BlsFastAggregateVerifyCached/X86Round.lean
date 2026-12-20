import Proofs.BlsFastAggregateVerifyCached.X86Journey

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}

open Crypto.BlsG1Double (onCurve)
open Crypto.BlsCoreVerify.X86_64.Stages (KeySite KeyRun)

variable (h : LoopSite l msg dst base fast auth a) (r : LoopSite l msg dst base fast right b) (same : a.regs.get .rsp = b.regs.get .rsp)
  (g : LoopTop l msg base a keys n (i::tail) point c s) (other : LoopTop l msg base b keys n (i::tail) point d t)
  (ok : i < l.table.count) (valid : ValidCache l.table.count c) (good : ValidCache l.table.count d)
  (hits : SameHits keys l.table.count (i::tail) c d)
  (curve : onCurve point) (accepted : G1.keyValidatePoint (keys i) = .ok q)

include h r same g other ok valid good hits in
theorem LoopTop.resolve :
    ∃ e u f, List.length e ≤ BlsKeyValidatePoint.X86_64.instructionBound fast + 160 ∧
      Journey fast base auth s e u ∧ Journey fast base right t e f ∧
      Resolved l msg base a n i (i::tail).length keys c point u ∧ Resolved l msg base b n i (i::tail).length keys d point f := by
  have hi : l.table.reads i := ⟨Table.member_of_drop g.progress,ok⟩
  obtain ⟨x,y,e,len,head,head',lhs,rhs⟩ :=
    g.probe_pair h.toCompareAccess ok r.toCompareAccess other same hits
  have matchKey := (hits i List.mem_cons_self ok).2
  by_cases warm : (c i).hit (keys i)
  · obtain ⟨u,f,k,nk,m,m',z,z'⟩ :=
      lhs.hit_pair h.toCompareAccess g ok warm valid r.toCompareAccess other rhs (matchKey.mp warm) good
    refine ⟨e ++ k,u,f,?_,.append (.wrapper head) (.wrapper m),
      .append (.wrapper head') (.wrapper m'),z,z'⟩
    rw [List.length_append]
    omega
  have cold := mt matchKey.mpr warm
  obtain ⟨args,na,call,call',start,start'⟩ :=
    lhs.miss_pair h.toCallAccess g ok warm r.toCallAccess other rhs cold same
  obtain ⟨run,u,f,nu,v,v',found,found'⟩ := start.pair h.entry.inputs r.entry.inputs start' hi same
    (h.validation hi start) (r.validation hi start')
  obtain ⟨out,out',write,nw,w,w',z,z'⟩ :=
    found.write_pair h.toWriteAccess hi r.toWriteAccess found' warm cold same
  refine ⟨_,out,out',?_,
    .append (.wrapper head) (.append (.wrapper call) (.append (.validate v) (.wrapper w))),
    .append (.wrapper head') (.append (.wrapper call') (.append (.validate v') (.wrapper w'))),z,z'⟩
  simp only [List.length_append]
  omega

include h r same g ok valid good curve accepted in
theorem LoopTop.combine {x y : Cpu} (lhs : Resolved l msg base a n i (i::tail).length keys c point x) (rhs : Resolved l msg base b n i (i::tail).length keys d point y) :
    ∃ e u f, List.length e ≤ additionBound fast + 48 ∧
      Journey fast base auth x e u ∧ Journey fast base right y e f ∧
      Following l msg base a keys (n+1) tail (G1.add point q) (updated keys c i) u ∧ Following l msg base b keys (n+1) tail (G1.add point q) (updated keys d i) f := by
  have hi : l.table.reads i := ⟨Table.member_of_drop g.progress,ok⟩
  obtain ⟨args,na,call,call',start,start'⟩ :=
    lhs.add_pair h.toCallAccess ok accepted valid r.toCallAccess rhs good same
  obtain ⟨e,u,f,ne,v,v',found,found'⟩ := start.joint h r same curve accepted start' hi
  obtain ⟨m,nm,mp,mp',moved,moved'⟩ := found.move_pair h.toShiftAccess h.entry.inputs
    r.toShiftAccess r.entry.inputs found' same
  have length : n+1+tail.length = l.table.indices.length := by
    have := g.length
    rw [List.length_cons] at this
    omega
  obtain ⟨k,nk,p,p',out,out'⟩ := moved.pair h.toRoundAccess (Table.drop_next g.progress)
    length r.toRoundAccess moved' same
  refine ⟨_,_,_,?_,
    .append (.wrapper call) (.append v (.append (.move mp) (.wrapper (.wrapper p)))),
    .append (.wrapper call') (.append v' (.append (.move mp') (.wrapper (.wrapper p')))),out,out'⟩
  simp only [List.length_append]
  omega

#print axioms LoopTop.resolve
#print axioms LoopTop.combine

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
