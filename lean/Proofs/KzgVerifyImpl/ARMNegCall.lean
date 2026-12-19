import Proofs.KzgVerifyImpl.ARMJoin
import Proofs.KzgVerifyImpl.ARMNeg
import Proofs.KzgVerifyImpl.ScalarSlots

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

open Crypto.KzgFrNeg
open Crypto.KzgFrNeg.ARM64


def negSite (late : Bool) : CallSite := if late then .negZ else .negY
def negBase (base : Address) := base + BitVec.ofInt 64 CallSite.negY.delta

variable {late : Bool}

theorem Launched.negArgs (h : Launched l arg base a s (negSite late)) :
    inputAddr s = l.scalarInput late ∧ resultAddr s = l.work := by
  have r := h.regs.actual
  cases late <;> exact r

structure NegSite (base : Address) (cpu : State) : Prop where
  code : (image base).CodeLoaded cpu.mem
  codeExtent : (imageRegion base).Valid
  constantsExtent : (modulusRegion base).Valid
  constantsMatch : readWords cpu.mem (base + BitVec.ofNat 64 arm64ModulusOffset) = modulusWords
  codeDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (imageRegion base)
  constantsDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (modulusRegion base)
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  readInput : ∀ p, (fieldRegion (inputAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (modulusRegion base).Contains p → cpu.mem.canRead p 1 = true
  writeResult : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true

def negCall (p : Entry l arg base a) (h : Launched l arg base a s (negSite late))
    (g : NegSite (negBase base) s) : Invocation (negBase base) := by
  have src := h.negArgs.1
  have dst := h.negArgs.2
  have v := p.space.layout
  have value := (h.data.operands.scalarInput late).range
  exact {
    cpu := s
    pc := by cases late <;> exact h.regs.pc
    live := h.regs.live
    code := g.code
    codeExtent := g.codeExtent
    constantsExtent := g.constantsExtent
    constantsMatch := g.constantsMatch
    valid := by rw [src];exact value
    resultExtent := by rw [dst];exact v.negSpace.1
    inputExtent := by rw [src];exact (v.scalarInput late).1
    codeDisjoint := g.codeDisjoint
    constantsDisjoint := g.constantsDisjoint
    alignedResult := by rw [dst];exact v.aligned .work
    alignedInput := by rw [src];exact v.aligned (sourceSlot late)
    alignedStack := g.alignedStack
    alignedReturn := g.alignedReturn
    readInput := g.readInput
    readConstants := g.readConstants
    writeResult := g.writeResult
    inputDisjoint := by rw [dst,src];exact v.negSeparate late }

#print axioms negCall

#print axioms Launched.negArgs

end Crypto.Kzg.VerifyImpl.ARM64.Stages
