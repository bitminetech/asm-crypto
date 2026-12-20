import Proofs.KzgVerifyImpl.RISCVJoin
import Proofs.KzgVerifyImpl.Flip
import Proofs.BlsG2Uncompress.RISCVNegCall

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : CPU}

open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFp2NegStandard
open Crypto.BlsFp2NegStandard.RISCV64
open Crypto.BlsFpSub.RISCV64 (readLimbs)

def flipBase (base : Addr) := base + BitVec.ofInt 64 CallSite.negH.delta

theorem Launched.flipArgs (h : Launched l arg base a s .negH) :
    s.reg 10#5 = fromPtr l base .h + 96#64 ∧ s.reg 11#5 = l.h + 96#64 := by
  have eq : base + BitVec.ofInt 64 (riscvTwistDelta + 96) = fromPtr l base .h + 96#64 := by
    change base + _ = base + _ + _
    rw [BitVec.add_assoc]
    rfl
  exact ⟨h.regs.actual.1.trans eq,h.regs.actual.2⟩

theorem Launched.flipInput (p : Entry l arg base a) (m : Materials l base a)
    (h : Launched l arg base a s .negH) : TwistInput l (stack a) (memory s) (fromPtr l base .h) := by
  have f := h.effect p
  have lit := m.twistValues.move m.twist.valid m.one.valid (m.twist.keep f) (m.one.keep f)
  exact Constant.input p.space.layout m.twist lit

theorem Launched.flipStack (h : Launched l arg base a s .negH) :
    Crypto.BlsFp2NegStandard.RISCV64.stack s = Crypto.HMACSHA256.stackRegion (stack a).child 112 := by
  unfold Crypto.BlsFp2NegStandard.RISCV64.stack Crypto.Poly1305.RISCV64.savedBase
  rw [h.regs.sp]
  rfl

structure FlipSite (s : CPU) : Prop where
  even : s.pc.toNat % 2 = 0
  linked : (s.reg 1#5).toNat % 2 = 0
  tableValid : (constants s).Valid
  stackPool : (Crypto.BlsFp2NegStandard.RISCV64.stack s).Disjoint (constants s)
  dstPool : (destination s).Disjoint (constants s)
  modulus : readLimbs s.mem (constants s).base = modulusWords
  placed : Crypto.BlsFp2NegStandard.RISCV64.Placed s s
  permissions : Permissions s s

theorem flipCall (p : Entry l arg base a) (m : Materials l base a)
    (h : Launched l arg base a s .negH) (g : FlipSite s) : Boundary s := by
  have val := h.flipInput p m
  have v := p.space.layout
  have src := h.flipArgs.1
  have dst := h.flipArgs.2
  have inp : left s = ordinate (fromPtr l base .h) := by unfold left;rw [src];rfl
  have out : destination s = ordinate l.h := by unfold destination;rw [dst];rfl
  have fit : 112 ≤ (stack a).depth := by change 112 ≤ 3952; decide
  have leftFar : (Crypto.BlsFp2NegStandard.RISCV64.stack s).Disjoint (left s) := by
    rw [h.flipStack,inp]
    exact fun u hit => val.stack u ⟨Stack.child_in p.space.room fit u hit.1,hit.2⟩
  have outputFar : (Crypto.BlsFp2NegStandard.RISCV64.stack s).Disjoint (destination s) := by
    rw [h.flipStack,out]
    exact fun u hit => p.space.saved .h u ⟨Stack.child_in p.space.room fit u hit.1,v.ordinateSpace.2.1 u hit.2⟩
  exact {
    even := g.even
    linked := g.linked
    dstValid := by rw [out];exact v.ordinateSpace.1
    leftValid := by rw [inp];exact val.valid
    tableValid := g.tableValid
    stackValid := by rw [h.flipStack];exact Stack.child_valid p.space.room fit
    stackLeft := leftFar
    stackOutput := outputFar
    stackPool := g.stackPool
    dstPool := g.dstPool
    disjointInput := by rw [out,inp];exact val.separate
    canonicalLeft := by rw [inp];exact val.canonical
    modulus := g.modulus }

#print axioms Launched.flipArgs
#print axioms Launched.flipInput
#print axioms Launched.flipStack
#print axioms flipCall

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
