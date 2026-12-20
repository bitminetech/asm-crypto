import Proofs.KzgVerifyImpl.ARMJoin
import Proofs.KzgVerifyImpl.Flip
import Proofs.BlsG2Uncompress.ARMNegBody

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : State}

open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFp2NegStandard
open Crypto.BlsFp2NegStandard.ARM64
open Crypto.BlsFpNeg.ARM64 (readWords)

def flipBase (base : Address) := base + BitVec.ofInt 64 CallSite.negH.delta

theorem Launched.flipArgs (h : Launched l arg base a s .negH) :
    leftAddr s = fromPtr l base .h + 96#64 ∧ resultAddr s = l.h + 96#64 := by
  have eq : base + BitVec.ofInt 64 (arm64TwistDelta + 96) = fromPtr l base .h + 96#64 := by
    change base + _ = base + _ + _
    rw [BitVec.add_assoc]
    rfl
  exact ⟨h.regs.actual.1.trans eq,h.regs.actual.2⟩

theorem Launched.flipInput (p : Entry l arg base a) (m : Materials l base a)
    (h : Launched l arg base a s .negH) : TwistInput l (stack a) (memory s) (fromPtr l base .h) := by
  have f := h.effect p
  have lit := m.twistValues.move m.twist.valid m.one.valid (m.twist.keep f) (m.one.keep f)
  exact Constant.input p.space.layout m.twist lit

structure FlipSite (base : Address) (cpu : State) : Prop where
  code : (Crypto.BlsFp2NegStandard.ARM64.program base).CodeLoaded cpu.mem
  codeExtent : (Crypto.BlsFp2NegStandard.ARM64.imageRegion base).Valid
  constantsExtent : (modulusRegion base).Valid
  constantsMatch : readWords cpu.mem (base + BitVec.ofInt 64 arm64ReferenceDelta) = modulusWords
  codeDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (Crypto.BlsFp2NegStandard.ARM64.imageRegion base)
  constantsDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (modulusRegion base)
  alignedLeft : (leftAddr cpu).toNat % 8 = 0
  alignedConstants : (modulusRegion base).base.toNat % 8 = 0
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  readLeft : ∀ p, (fieldRegion (leftAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (modulusRegion base).Contains p → cpu.mem.canRead p 1 = true
  writeResult : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true

def flipCall (p : Entry l arg base a) (m : Materials l base a)
    (h : Launched l arg base a s .negH) (g : FlipSite (flipBase base) s) : AmbientInvocation (flipBase base) := by
  have val := h.flipInput p m
  have v := p.space.layout
  have src := h.flipArgs.1
  have dst := h.flipArgs.2
  exact {
    cpu := s
    pc := h.regs.pc
    live := h.regs.live
    code := g.code
    codeExtent := g.codeExtent
    constantsExtent := g.constantsExtent
    constantsMatch := g.constantsMatch
    leftValid := by rw [src];exact val.canonical
    resultExtent := by rw [dst];exact v.ordinateSpace.1
    leftExtent := by rw [src];exact val.valid
    leftDisjoint := by rw [dst,src];exact val.separate
    codeDisjoint := g.codeDisjoint
    constantsDisjoint := g.constantsDisjoint
    alignedResult := by rw [dst];exact v.ordinateSpace.2.2
    alignedLeft := g.alignedLeft
    alignedConstants := g.alignedConstants
    alignedStack := g.alignedStack
    alignedReturn := g.alignedReturn
    readLeft := g.readLeft
    readConstants := g.readConstants
    writeResult := g.writeResult }

#print axioms flipCall

#print axioms Launched.flipArgs
#print axioms Launched.flipInput

end Crypto.Kzg.VerifyImpl.ARM64.Stages
