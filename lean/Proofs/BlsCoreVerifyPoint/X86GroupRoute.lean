import Proofs.BlsCoreVerifyPoint.X86GroupResult

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (aligned_plus flip)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2InSubgroup (Callee Buffers locations workRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsG2InSubgroup.X86_64 (loc slot flagRegion usage entrySaved childLink activeStack)

open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.BlsG2Mul.Standard.X86_64 (CanRead)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2InSubgroup (Site)
open Crypto.BlsG2InSubgroup.X86_64 (Resources scopeAt target atIndex instructions entryLink link image subgroupStatic Tables)

open Crypto.BlsG2InSubgroup.X86_64 (Same Complete native_pair stepsBound inputPoint Walk)
open Crypto.BlsG2InSubgroup (test bit)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

def AfterGroup (l : Layout) (msg : Input l.hash l.msg) (base : Val) (a s : Cpu) (word : Val) :=
  if word = 0 then Rejected l msg base a s
  else Progress l msg base a s 87 ∧ Checked l (wire l (memory a)) (memory s)

theorem Tested.after (h : Tested l msg base a s) {word : Val}
    (value : (memory s).read64 (stack a).body = word) (r : Routed l msg base a s t (destination word)) :
    AfterGroup l msg base a t word := by
  by_cases z : word = 0
  · have n : destination word = 671 := if_pos z
    rw [n] at r
    rw [AfterGroup,if_pos z]
    exact ⟨r.toProgress,by rw [r.same];exact h.reject (value.trans z)⟩
  · have n : destination word = 87 := if_neg z
    rw [n] at r
    rw [AfterGroup,if_neg z]
    exact ⟨r.toProgress,by rw [r.same];exact h.accept (by rw [value];exact z)⟩

theorem tested_paired (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (x : Tested l msg base a s) (y : Tested l msg base b t)
    (same : (a.regs.get .rsp) = (b.regs.get .rsp)) (sig : wire l (memory a) = wire l (memory b)) :
    ∃ e u v, List.length e = 2 ∧ LinkedReplay (profileWrapperFamily fast base) auth s e u ∧ LinkedReplay (profileWrapperFamily fast base) right t e v ∧
      AfterGroup l msg base a u (predicateWord l a) ∧ AfterGroup l msg base b v (predicateWord l a) := by
  have eq : (stack a).body = (stack b).body := by simp only [stack,Stack.body,same]
  have pub : predicateWord l a = predicateWord l b := by unfold predicateWord;rw [sig]
  have value := y.value.trans pub.symm
  obtain ⟨u,lft,ra⟩ := x.progress.test p x.value
  obtain ⟨v,rgt,rb⟩ := y.progress.test q value
  rw [← eq] at rgt
  exact ⟨_,u,v,rfl,lft,rgt,x.after x.value ra,y.after value rb⟩

theorem arrive_group (p : Entry l msg dst base fast auth a) (h : Progress l msg base a s CallSite.group.start)
    (ok : Parsed l (wire l (memory a)) (memory s)) :
    Arrived l msg fast base a (entered fast .group s) .group ∧ Parsed l (wire l (memory a)) (memory (entered fast .group s)) := by
  obtain ⟨landed,work,out⟩ := h.arrive p .group
  have layout := p.inputs.space.layout
  exact ⟨landed,ok.keep layout (work.sub (layout.inside .signature)) out⟩

theorem group_public (same : (a.regs.get .rsp) = (b.regs.get .rsp)) (x : Landing l msg (stack a) fast base .group s) (y : Landing l msg (stack b) fast base .group t) :
    Same s t := by
  have eq : stack a = stack b := by simp only [stack,same]
  exact ⟨x.sp.trans ((congrArg Stack.child eq).trans y.sp.symm),
    x.actual.1.trans y.actual.1.symm,x.actual.2.trans ((congrArg Stack.body eq).trans y.actual.2.symm),
    x.link.trans y.link.symm⟩

theorem Entry.group (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (hs : Progress l msg base a s CallSite.group.start) (ht : Progress l msg base b t CallSite.group.start)
    (ok : Parsed l (wire l (memory a)) (memory s)) (ok' : Parsed l (wire l (memory b)) (memory t))
    (left : letI : FeatureProfile := ⟨fast⟩
    GroupSite (groupBase fast base) auth (entered fast .group s)) (rightSite : letI : FeatureProfile := ⟨fast⟩
    GroupSite (groupBase fast base) right (entered fast .group t))
    (same : (a.regs.get .rsp) = (b.regs.get .rsp)) (sig : wire l (memory a) = wire l (memory b)) :
    ∃ front body back sa sb u v, List.length front ≤ 6 ∧
      List.length body ≤ groupBound fast ∧ List.length back = 2 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s front (entered fast .group s) ∧ LinkedReplay (profileWrapperFamily fast base) right t front (entered fast .group t) ∧
      GroupRun fast (groupBase fast base) auth (entered fast .group s) body sa ∧
      GroupRun fast (groupBase fast base) right (entered fast .group t) body sb ∧
      LinkedReplay (profileWrapperFamily fast base) auth sa back u ∧ LinkedReplay (profileWrapperFamily fast base) right sb back v ∧
      AfterGroup l msg base a u (predicateWord l a) ∧ AfterGroup l msg base b v (predicateWord l a) := by
  letI : FeatureProfile := ⟨fast⟩
  obtain ⟨front,n,i,j⟩ := hs.jump_pair p q .group ht same
  obtain ⟨x,aok⟩ := arrive_group p hs ok
  obtain ⟨y,bok⟩ := arrive_group q ht ok'
  have pub := group_public same x.landing y.landing
  obtain ⟨body,sa,sb,m,lft,rgt,r1,r2⟩ := group_native fast
    (group_call p x.landing aok left) (group_call q y.landing bok rightSite) pub
  have g := x.tested p aok lft r1
  have h := y.tested q bok rgt r2
  obtain ⟨back,u,v,k,r,w,lok,rok⟩ := tested_paired p q g h same sig
  exact ⟨front,body,back,sa,sb,u,v,n,m,k,i,j,lft,rgt,r,w,lok,rok⟩

#print axioms Tested.after
#print axioms tested_paired
#print axioms arrive_group
#print axioms group_public
#print axioms Entry.group

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
