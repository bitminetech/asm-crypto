import Proofs.BlsCoreVerifyPoint.RISCVGroupResult

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (aligned_plus flip)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2InSubgroup (Callee Buffers locations workRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsG2InSubgroup.RISCV64 (loc slot flagRegion usage frame low)

open Crypto.RISCV64.SailPort
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)
open Crypto.BlsG2InSubgroup.RISCV64 (Resources scopeAt Program subgroupStatic subgroupPools target Tables)

open Crypto.BlsG2InSubgroup.RISCV64 (Same Complete native_pair stepsBound inputPoint Physical Retired)
open Crypto.BlsG2InSubgroup (test bit)

def AfterGroup (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a s : CPU) (word : Addr) :=
  if word = 0 then AtExit l msg base a s
  else Progress l msg base a s 70 ∧ Checked l (wire l (memory a)) (memory s)

theorem Tested.after (h : Tested l msg base a s) {word : Addr}
    (value : (memory s).read64 (stack a).body = word) (r : Routed l msg base a s t (destination word)) :
    AfterGroup l msg base a t word := by
  by_cases z : word = 0
  · have n : destination word = 220 := if_pos z
    rw [n] at r
    rw [AfterGroup,if_pos z]
    exact ⟨r.toProgress,by rw [r.same];exact h.reject (value.trans z)⟩
  · have n : destination word = 70 := if_neg z
    rw [n] at r
    rw [AfterGroup,if_neg z]
    exact ⟨r.toProgress,by rw [r.same];exact h.accept (by rw [value];exact z)⟩

theorem tested_paired (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Tested l msg base a s) (y : Tested l msg base b t)
    (same : (a.reg 2#5) = (b.reg 2#5)) (sig : wire l (memory a) = wire l (memory b)) :
    ∃ e u v, List.length e = 2 ∧ Replay base s e u ∧ Replay base t e v ∧
      AfterGroup l msg base a u (predicateWord l a) ∧ AfterGroup l msg base b v (predicateWord l a) := by
  have eq : (stack a).body = (stack b).body := by simp only [stack,Stack.body,same]
  have pub : predicateWord l a = predicateWord l b := by unfold predicateWord;rw [sig]
  have value := y.value.trans pub.symm
  obtain ⟨u,lft,ra⟩ := x.progress.test p x.value
  obtain ⟨v,rgt,rb⟩ := y.progress.test q value
  rw [← eq] at rgt
  exact ⟨_,u,v,rfl,lft,rgt,x.after x.value ra,y.after value rb⟩

theorem arrive_group (p : Entry l msg dst base a) (h : Progress l msg base a s CallSite.group.start)
    (ok : Parsed l (wire l (memory a)) (memory s)) :
    Arrived l msg base a (entered .group base s) .group ∧ Parsed l (wire l (memory a)) (memory (entered .group base s)) := by
  obtain ⟨landed,work,out⟩ := h.arrive p .group
  have layout := p.inputs.space.layout
  exact ⟨landed,ok.keep layout (work.sub (layout.inside .signature)) out⟩

theorem group_public (same : (a.reg 2#5) = (b.reg 2#5)) (x : Landing l msg (stack a) base .group s) (y : Landing l msg (stack b) base .group t) :
    Same s t := by
  have eq : stack a = stack b := by simp only [stack,same]
  exact ⟨x.pc.trans y.pc.symm,x.sp.trans ((congrArg Stack.child eq).trans y.sp.symm),
    x.actual.1.trans y.actual.1.symm,x.actual.2.trans ((congrArg Stack.body eq).trans y.actual.2.symm),
    x.link.trans y.link.symm⟩

theorem Entry.group (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (hs : Progress l msg base a s CallSite.group.start) (ht : Progress l msg base b t CallSite.group.start)
    (ok : Parsed l (wire l (memory a)) (memory s)) (ok' : Parsed l (wire l (memory b)) (memory t))
    (left : GroupSite (groupBase base) (entered .group base s)) (rightSite : GroupSite (groupBase base) (entered .group base t))
    (startA : (group_call p (arrive_group p hs ok).1.landing (arrive_group p hs ok).2 left).Environment)
    (startB : (group_call q (arrive_group q ht ok').1.landing (arrive_group q ht ok').2 rightSite).Environment)
    (same : (a.reg 2#5) = (b.reg 2#5)) (sig : wire l (memory a) = wire l (memory b)) :
    ∃ front body back sa sb u v, List.length front ≤ 7 ∧
      List.length body ≤ stepsBound ∧ List.length back = 2 ∧
      Replay base s front (entered .group base s) ∧ Replay base t front (entered .group base t) ∧
      GroupRun (groupBase base) (entered .group base s) body sa ∧
      GroupRun (groupBase base) (entered .group base t) body sb ∧
      Replay base sa back u ∧ Replay base sb back v ∧
      CodeLoadedAt base sa ∧ CodeLoadedAt base sb ∧
      AfterGroup l msg base a u (predicateWord l a) ∧ AfterGroup l msg base b v (predicateWord l a) := by
  obtain ⟨front,n,i,j⟩ := hs.jump_pair p q .group ht same
  obtain ⟨x,aok⟩ := arrive_group p hs ok
  obtain ⟨y,bok⟩ := arrive_group q ht ok'
  have pub := group_public same x.landing y.landing
  obtain ⟨body,sa,sb,m,lft,rgt,r1,r2⟩ := group_native
    (group_call p x.landing aok left) (group_call q y.landing bok rightSite) startA startB pub
  have g := x.tested p aok lft r1
  have h := y.tested q bok rgt r2
  obtain ⟨back,u,v,k,r,w,lok,rok⟩ := tested_paired p q g h same sig
  exact ⟨front,body,back,sa,sb,u,v,n,m,k,i,j,lft,rgt,r,w,
    p.image _ (g.progress.effect p),q.image _ (h.progress.effect q),lok,rok⟩

#print axioms Tested.after
#print axioms tested_paired
#print axioms arrive_group
#print axioms group_public
#print axioms Entry.group

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
