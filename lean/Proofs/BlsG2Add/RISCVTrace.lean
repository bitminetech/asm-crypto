import Proofs.BlsG2Add.RISCVCoreTrace
import Proofs.BlsG2Add.RISCVCount

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow)

private theorem double_events {base : Addr} {a b : Invocation base} (same : SamePublic a.cpu b.cpu)
    {s t u v : CPU} {e f : List (List Access)}
    (left : AtWrapper a.cpu s 450) (right : AtWrapper b.cpu t 450)
    (enterA : DoubleHandoff a s (enteredDouble s) u e)
    (enterB : DoubleHandoff b t (enteredDouble t) v f) :
    e = f := by
  obtain ⟨x,sealedA,traceA,rfl⟩ := enterA.used
  obtain ⟨y,sealedB,traceB,rfl⟩ := enterB.used
  have paired := wrapper_public same left right
  have entered := public_fragment (ops := doubleCallCode) (selected := [])
    (by decide +kernel) paired
  rw [entered.1]
  apply congrArg (fun body => Crypto.AES128CTR.RISCV64.observations doubleCallCode t ++ body)
  let A := doubleInvocation a enterA.callee
  let B := doubleInvocation b enterB.callee
  have loc : (doubleAnchor a.cpu).pc = (doubleAnchor b.cpu).pc := by simp [doubleAnchor,same.pc]
  have rel : BlsG2Double.RISCV64.SamePublic A.cpu B.cpu := by
    refine ⟨enterA.callee.pc.trans (loc.trans enterB.callee.pc.symm),
      enterA.callee.stack.trans ((congrArg Layout.work same.layout).trans enterB.callee.stack.symm),
      enterA.callee.src.trans ((congrArg Layout.first same.layout).trans enterB.callee.src.symm),
      enterA.callee.dst.trans ((congrArg Layout.work same.layout).trans enterB.callee.dst.symm),?_⟩
    change (enteredDouble s).reg 1#5 = (enteredDouble t).reg 1#5
    rw [(double_call_effect s).2.2.1,(double_call_effect t).2.2.1,paired.pc]
  change BlsG2Double.RISCV64.Transcript A sealedA x at traceA
  change BlsG2Double.RISCV64.Transcript B sealedB y at traceB
  have both {x y : Addr} (u : BlsG2Double.RISCV64.Invocation x) (v : BlsG2Double.RISCV64.Invocation y)
      {m n : CPU} {e f : List (List Access)} (paired : BlsG2Double.RISCV64.SamePublic u.cpu v.cpu)
      (p : BlsG2Double.RISCV64.Transcript u m e) (q : BlsG2Double.RISCV64.Transcript v n f) : e = f := by
    have eq := u.pc.symm.trans (paired.pc.trans v.pc)
    cases eq
    exact BlsG2Double.RISCV64.transcript_public u v paired p q
  exact both A B rel traceA traceB

theorem call_public {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {outA outB : CPU} {e f : List (List Access)} (one : CallRoute a outA e) (two : CallRoute b outB f) :
    e = f := by
  obtain ⟨coreA,pointA,arithmeticA,doublingA,coreRouteA,beforeA,doubledA,identityA,_,_,rfl⟩ := one.phases
  obtain ⟨coreB,pointB,arithmeticB,doublingB,coreRouteB,beforeB,doubledB,identityB,_,_,rfl⟩ := two.phases
  have paired := wrapper_public same doubledA.ready doubledB.ready
  have first := identity_public pointA pointB paired (src := 9) (d := 22) (by decide +kernel) (by decide +kernel)
  have second := identity_public (testedFirst pointA) (testedFirst pointB) first.2
    (src := 18) (d := 23) (by decide +kernel) (by decide +kernel)
  have fill := fill_public (wrapper_public same identityA.ready identityB.ready)
  have pick := select_public fill.2
  rw [core_public same coreRouteA coreRouteB,double_events same beforeA beforeB doubledA doubledB,
    first.1,second.1,fill.1,pick.1,return_public pick.2]

end Crypto.BlsG2Add.RISCV64
