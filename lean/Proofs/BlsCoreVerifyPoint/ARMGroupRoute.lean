import Proofs.BlsCoreVerifyPoint.ARMGroupResult

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (aligned_plus flip)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2InSubgroup (Callee Buffers locations workRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsG2InSubgroup.ARM64 (loc slot flagRegion usage frame low)

open Crypto.BlsG2InSubgroup.ARM64 (Resources scopeAt imageRegion constants LinkedTables)

open Crypto.BlsG2InSubgroup.ARM64 (Same Complete native_pair stepsBound inputPoint clipped)
open Crypto.BlsG2InSubgroup (test bit)
open Crypto.ARM64.Imported (observedAccessEvent)
open Crypto.Baseline (CallAccess)
open Crypto.BlsG2Mul.ARM64 (read_view)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

def AfterGroup (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a s : State) (word : Address) :=
  if word = 0 then Rejected l msg base a s
  else Progress l msg base a s 92 ∧ Checked l (wire l (memory a)) (memory s)

theorem Tested.after (h : Tested l msg base a s) {word : Address}
    (value : (memory s).read64 (stack a).body = word) (r : Routed l msg base a s t (destination word)) :
    AfterGroup l msg base a t word := by
  by_cases z : word = 0
  · have n : destination word = 328 := if_pos z
    rw [n] at r
    rw [AfterGroup,if_pos z]
    exact ⟨r.toProgress,by rw [r.same];exact h.reject (value.trans z)⟩
  · have n : destination word = 92 := if_neg z
    rw [n] at r
    rw [AfterGroup,if_neg z]
    exact ⟨r.toProgress,by rw [r.same];exact h.accept (by rw [value];exact z)⟩

theorem tested_paired (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Tested l msg base a s) (y : Tested l msg base b t)
    (same : (a.sp) = (b.sp)) (sig : wire l (memory a) = wire l (memory b)) :
    ∃ e u v, List.length e = 2 ∧ LinkedExecution (imageAt base) s e u ∧ LinkedExecution (imageAt base) t e v ∧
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
    Arrived l msg base a (entered .group s) .group ∧ Parsed l (wire l (memory a)) (memory (entered .group s)) := by
  obtain ⟨landed,work,out⟩ := h.arrive p .group
  have layout := p.inputs.space.layout
  exact ⟨landed,ok.keep layout (work.sub (layout.inside .signature)) out⟩

theorem group_public (same : (a.sp) = (b.sp)) (x : Landing l msg (stack a) base .group s) (y : Landing l msg (stack b) base .group t) :
    Same s t := by
  have eq : stack a = stack b := by simp only [stack,same]
  exact ⟨x.sp.trans ((congrArg Stack.child eq).trans y.sp.symm),
    x.actual.1.trans y.actual.1.symm,x.actual.2.trans ((congrArg Stack.body eq).trans y.actual.2.symm),
    x.link.trans y.link.symm⟩

theorem Entry.group (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (hs : Progress l msg base a s CallSite.group.start) (ht : Progress l msg base b t CallSite.group.start)
    (ok : Parsed l (wire l (memory a)) (memory s)) (ok' : Parsed l (wire l (memory b)) (memory t))
    (left : GroupSite (groupBase base) (entered .group s)) (rightSite : GroupSite (groupBase base) (entered .group t))
    (same : (a.sp) = (b.sp)) (sig : wire l (memory a) = wire l (memory b)) :
    ∃ front body back sa sb u v, List.length front ≤ 6 ∧
      List.length body ≤ stepsBound ∧ List.length back = 2 ∧
      LinkedExecution (imageAt base) s front (entered .group s) ∧ LinkedExecution (imageAt base) t front (entered .group t) ∧
      GroupRun (groupBase base) (entered .group s) body sa ∧
      GroupRun (groupBase base) (entered .group t) body sb ∧
      LinkedExecution (imageAt base) sa back u ∧ LinkedExecution (imageAt base) sb back v ∧
      AfterGroup l msg base a u (predicateWord l a) ∧ AfterGroup l msg base b v (predicateWord l a) := by
  obtain ⟨front,n,i,j⟩ := hs.jump_pair p q .group ht same
  obtain ⟨x,aok⟩ := arrive_group p hs ok
  obtain ⟨y,bok⟩ := arrive_group q ht ok'
  have pub := group_public same x.landing y.landing
  obtain ⟨body,sa,sb,m,lft,rgt,r1,r2⟩ := group_native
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

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
