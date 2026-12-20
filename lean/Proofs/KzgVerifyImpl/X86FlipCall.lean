import Proofs.KzgVerifyImpl.X86Join
import Proofs.KzgVerifyImpl.Flip
import Proofs.BlsG2Uncompress.X86NegFamily

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFp2NegStandard
open Crypto.BlsFp2NegStandard.X86_64
open Crypto.BlsFpNeg.X86_64.Standard (memoryWords)

def flipBase (fast : Bool) (base : Val) := CallSite.negH.target fast base

theorem Launched.flipArgs (h : Launched l arg fast base a s .negH) :
    s.regs.get .rdi = fromPtr l base .h + 96#64 ∧ s.regs.get .rsi = l.h + 96#64 := by
  have eq : base + BitVec.ofInt 64 (x86TwistDelta + 96) = fromPtr l base .h + 96#64 := by
    change base + _ = base + _ + _
    rw [BitVec.add_assoc]
    rfl
  exact ⟨h.regs.actual.1.trans eq,h.regs.actual.2⟩

theorem Launched.flipInput (p : Entry l arg base fast auth a) (m : Materials l base auth a)
    (h : Launched l arg fast base a s .negH) : TwistInput l (stack a) (memory s) (fromPtr l base .h) := by
  have f := h.effect p
  have lit := m.twistValues.move m.twist.valid m.one.valid (m.twist.keep f) (m.one.keep f)
  exact Constant.input p.space.layout m.twist lit

theorem Launched.flipStack (h : Launched l arg fast base a s .negH) :
    scratch s = Crypto.HMACSHA256.stackRegion (stack a).child 64 := by
  unfold scratch
  rw [h.regs.sp]
  rfl

structure FlipSite (authority : Authority) (s : Cpu) : Prop where
  target : canonical (calleeAddr s.rip) = true
  lowerReturn : canonical (resume s.rip false) = true
  upperReturn : canonical (resume s.rip true) = true
  returnCanonical : canonical (s.mem.readSize .q (outerLink s).base) = true
  poolValid : (modulusTable s).Valid
  scratchPool : (scratch s).Disjoint (modulusTable s)
  resultPool : (destination s).Disjoint (modulusTable s)
  pool : memoryWords s (modulusTable s).base = modulusWords
  placed : Crypto.BlsFp2NegStandard.X86_64.Placed s s authority
  grants : Grants s authority

theorem flipCall (p : Entry l arg base fast auth a) (m : Materials l base auth a)
    (h : Launched l arg fast base a s .negH) (g : FlipSite auth s) : Boundary s := by
  have val := h.flipInput p m
  have v := p.space.layout
  have src := h.flipArgs.1
  have dst := h.flipArgs.2
  have inp : left s = ordinate (fromPtr l base .h) := by unfold left;rw [src];rfl
  have out : destination s = ordinate l.h := by unfold destination;rw [dst];rfl
  have fit : 64 ≤ (stack a).depth := by change 64 ≤ 3688; decide
  have leftFar : (scratch s).Disjoint (left s) := by
    rw [h.flipStack,inp]
    exact fun u hit => val.stack u ⟨Stack.child_in p.space.room fit u hit.1,hit.2⟩
  have outputFar : (scratch s).Disjoint (destination s) := by
    rw [h.flipStack,out]
    exact fun u hit => p.space.saved .h u ⟨Stack.child_in p.space.room fit u hit.1,v.ordinateSpace.2.1 u hit.2⟩
  have link : outerLink s = (stack a).returnSlot := by unfold outerLink;rw [h.regs.sp];rfl
  exact {
    live := h.regs.live
    target := g.target
    lowerReturn := g.lowerReturn
    upperReturn := g.upperReturn
    returnCanonical := g.returnCanonical
    dstValid := by rw [out];exact v.ordinateSpace.1
    leftValid := by rw [inp];exact val.valid
    poolValid := g.poolValid
    scratchValid := by rw [h.flipStack];exact Stack.child_valid p.space.room fit
    returnValid := by rw [link];exact return_valid p.space.room
    scratchLeft := leftFar
    scratchResult := outputFar
    scratchPool := g.scratchPool
    scratchReturn := by rw [h.flipStack,link];exact Stack.child_link p.space.room fit
    resultPool := g.resultPool
    resultReturn := by rw [out,link];exact fun u hit => p.space.saved .h u ⟨Stack.link_in p.space.room u hit.2,v.ordinateSpace.2.1 u hit.1⟩
    leftDisjoint := by rw [out,inp];exact val.separate
    leftBound := by rw [inp,← Crypto.BlsG2Uncompress.X86_64.neg_coefficients];exact val.canonical
    pool := g.pool }

#print axioms Launched.flipArgs
#print axioms Launched.flipInput
#print axioms Launched.flipStack
#print axioms flipCall

end Crypto.Kzg.VerifyImpl.X86_64.Stages
