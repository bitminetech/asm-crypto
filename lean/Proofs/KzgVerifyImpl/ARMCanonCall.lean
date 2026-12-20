import Proofs.KzgVerifyImpl.ARMNegResult
import Proofs.KzgVerifyImpl.Canonical
import Proofs.KzgFrCanonical.ARMCall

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

open Crypto.Kzg.FrCanonical.ARM64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.HMACSHA256 (stackRegion)

def canonSite (late : Bool) : CallSite := if late then .canonZ else .canonY
def canonBase (base : Address) := base + BitVec.ofInt 64 CallSite.canonY.delta

variable {late : Bool}

theorem canonOrigin (late : Bool) : origin (canonSite late) = negAfter late := by cases late <;> rfl

theorem Launched.canonArgs (h : Launched l arg base a s (canonSite late)) :
    s.readReg64 .x0 = l.work ∧ s.readReg64 .x1 = l.scalar := by
  have r := h.regs.actual
  cases late <;> exact r

theorem Launched.canonIO (h : Launched l arg base a s (canonSite late)) :
    inputRegion s = ⟨l.work,32⟩ ∧ outputRegion s = ⟨l.scalar,32⟩ := by
  rw [inputRegion,outputRegion,h.canonArgs.1,h.canonArgs.2]
  exact ⟨rfl,rfl⟩

theorem Launched.canonStack (h : Launched l arg base a s (canonSite late)) :
    Crypto.Kzg.FrCanonical.ARM64.stackRegion s = Crypto.HMACSHA256.stackRegion (stack a).child 128 := by
  unfold Crypto.Kzg.FrCanonical.ARM64.stackRegion locals
  rw [h.regs.sp]
  rfl

structure CanonSite (base : Address) (cpu : State) : Prop where
  image : (codeImage base).CodeLoaded cpu.mem
  multiplyImage : (Crypto.Kzg.FrMul.ARM64.program (multiplyBase base)).CodeLoaded cpu.mem
  stackAligned : cpu.spAligned = true
  savedAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  localAligned : locals cpu &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  constantAligned : (constantsRegion base).base.toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  multiplyValid : (multiplyRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  stackCode : (Crypto.Kzg.FrCanonical.ARM64.stackRegion cpu).Disjoint (codeRegion base)
  stackMultiply : (Crypto.Kzg.FrCanonical.ARM64.stackRegion cpu).Disjoint (multiplyRegion base)
  stackConstants : (Crypto.Kzg.FrCanonical.ARM64.stackRegion cpu).Disjoint (constantsRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputMultiply : (outputRegion cpu).Disjoint (multiplyRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (Crypto.Kzg.FrCanonical.ARM64.stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (Crypto.Kzg.FrCanonical.ARM64.stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  constantsMatch : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((constantsRegion base).base + 32#64) = BitVec.ofNat 64 negInverse

def canonCall (p : Entry l arg base a) (h : Launched l arg base a s (canonSite late))
    (g : CanonSite (canonBase base) s) : Crypto.Kzg.FrCanonical.ARM64.Invocation (canonBase base) := by
  have src := h.canonIO.1
  have dst := h.canonIO.2
  have v := p.space.layout
  have fit : 128 ≤ (stack a).depth := by change 128 ≤ 3856; decide
  have stackOK : (Crypto.Kzg.FrCanonical.ARM64.stackRegion s).Valid ∧ Within (Crypto.Kzg.FrCanonical.ARM64.stackRegion s) (stack a).full := by
    rw [h.canonStack]
    exact ⟨Stack.child_valid p.space.room fit,Stack.child_in p.space.room fit⟩
  exact {
    cpu := s
    live := h.regs.live
    pc := by cases late <;> exact h.regs.pc
    image := g.image
    multiplyImage := g.multiplyImage
    stackAligned := g.stackAligned
    savedAligned := g.savedAligned
    localAligned := g.localAligned
    returnAligned := g.returnAligned
    inputAligned := by rw [src];exact v.aligned .work
    outputAligned := by rw [dst];exact v.aligned .scalar
    constantAligned := g.constantAligned
    codeValid := g.codeValid
    stackValid := stackOK.1
    inputValid := by rw [src];exact v.negSpace.1
    outputValid := by rw [dst];exact v.scalarSpace.1
    multiplyValid := g.multiplyValid
    constantsValid := g.constantsValid
    outputInput := by rw [src,dst];exact v.canonSeparate
    stackInput := by rw [src];exact p.space.stackSlice stackOK.2 .work v.negSpace.2
    stackOutput := by rw [dst];exact p.space.stackSlice stackOK.2 .scalar v.scalarSpace.2
    stackCode := g.stackCode
    stackMultiply := g.stackMultiply
    stackConstants := g.stackConstants
    outputCode := g.outputCode
    outputMultiply := g.outputMultiply
    outputConstants := g.outputConstants
    readInput := g.readInput
    readConstants := g.readConstants
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    constantsMatch := g.constantsMatch
    inverseMatch := g.inverseMatch }

#print axioms canonCall

#print axioms canonOrigin
#print axioms Launched.canonArgs
#print axioms Launched.canonIO
#print axioms Launched.canonStack

end Crypto.Kzg.VerifyImpl.ARM64.Stages
