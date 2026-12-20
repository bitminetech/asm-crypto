import Proofs.KzgVerifyImpl.ARMJoin
import Proofs.KzgVerifyImpl.AddInputs
import Proofs.BlsG1Add.ARMStandardAmbient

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

open Crypto.BlsG1Add.Standard.ARM64
open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsG1Double (readPoint decode coordinates pointValue pointRegion)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Add.ARM64 (layout)

def addPBase (base : Address) := base + BitVec.ofInt 64 CallSite.addP.delta

theorem addPArgs (h : Launched l arg base a s .addP) :
    s.readReg64 .x0 = l.area ∧ s.readReg64 .x1 = l.work ∧ s.readReg64 .x2 = l.p := h.regs.actual

theorem addPStack (h : Launched l arg base a s .addP) :
    Crypto.BlsG1Add.Standard.ARM64.stackRegion s = Crypto.HMACSHA256.stackRegion (stack a).child 1424 := by
  unfold Crypto.BlsG1Add.Standard.ARM64.stackRegion
  rw [h.regs.sp]
  rfl

structure AddPSite (base : Address) (cpu : State) : Prop where
  code : Crypto.BlsG1Add.Standard.ARM64.ImagesLoaded base cpu
  codeValid : ∀ image, (Crypto.BlsG1Add.Standard.ARM64.imageRegion base image).Valid
  poolValid : ∀ op, (Crypto.BlsG1Add.Standard.ARM64.constantPool base op).Valid
  oneValid : (Crypto.BlsG1Add.Standard.ARM64.onePool base).Valid
  stackPool : ∀ op, (Crypto.BlsG1Add.Standard.ARM64.stackRegion cpu).Disjoint (Crypto.BlsG1Add.Standard.ARM64.constantPool base op)
  stackOne : (Crypto.BlsG1Add.Standard.ARM64.stackRegion cpu).Disjoint (Crypto.BlsG1Add.Standard.ARM64.onePool base)
  stackCode : ∀ image, (Crypto.BlsG1Add.Standard.ARM64.stackRegion cpu).Disjoint (Crypto.BlsG1Add.Standard.ARM64.imageRegion base image)
  outPool : ∀ op, (pointRegion (Crypto.BlsG1Add.ARM64.layout cpu).destination).Disjoint (Crypto.BlsG1Add.Standard.ARM64.constantPool base op)
  outOne : (pointRegion (Crypto.BlsG1Add.ARM64.layout cpu).destination).Disjoint (Crypto.BlsG1Add.Standard.ARM64.onePool base)
  outCode : ∀ image, (pointRegion (Crypto.BlsG1Add.ARM64.layout cpu).destination).Disjoint (Crypto.BlsG1Add.Standard.ARM64.imageRegion base image)
  readSource : ∀ second p, (pointRegion (source (Crypto.BlsG1Add.ARM64.layout cpu) second)).Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ op p, (Crypto.BlsG1Add.Standard.ARM64.constantPool base op).Contains p → cpu.mem.canRead p 1 = true
  readOne : ∀ p, (Crypto.BlsG1Add.Standard.ARM64.onePool base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (Crypto.BlsG1Add.Standard.ARM64.stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (Crypto.BlsG1Add.Standard.ARM64.stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (pointRegion (Crypto.BlsG1Add.ARM64.layout cpu).destination).Contains p → cpu.mem.canWrite p 1 = true
  aligned : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  modulusMatches : ∀ op, readWords cpu.mem (Crypto.BlsG1Add.Standard.ARM64.constantPool base op).base = modulusWords
  oneMatches : (readWords cpu.mem (Crypto.BlsG1Add.Standard.ARM64.onePool base).base).value = 2^384 % modulus
  inverseMatches : cpu.mem.read64 ((Crypto.BlsG1Add.Standard.ARM64.constantPool base .mul).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  alignedCode : base.toNat % 4 = 0

def addPCall (p : Entry l arg base a) (h : Launched l arg base a s .addP) (g : AddPSite (addPBase base) s) :
    Crypto.BlsG1Add.Standard.ARM64.Ambient.Call (addPBase base) := by
  have v := p.space.layout
  have curves := AfterMulP.curves h.data
  have x : (Crypto.BlsG1Add.ARM64.layout s).first = l.area := (addPArgs h).1
  have y : (Crypto.BlsG1Add.ARM64.layout s).second = l.work := (addPArgs h).2.1
  have z : (Crypto.BlsG1Add.ARM64.layout s).destination = l.p := (addPArgs h).2.2
  have fit : 1424 ≤ (stack a).depth := by change 1424 ≤ 3856;decide
  have i := AfterMulP.inputs h.data p.space fit (Crypto.BlsG1Add.ARM64.layout s) x y z
  exact {
    cpu := s
    pc := h.regs.pc
    live := h.regs.live
    code := g.code
    codeValid := g.codeValid
    poolValid := g.poolValid
    oneValid := g.oneValid
    stackValid := by rw [addPStack h];exact Stack.child_valid p.space.room fit
    sourceValid := i.sourceValid
    outputValid := by rw [z];exact v.extent .p
    disjoint := i.disjoint
    stackSource := by rw [addPStack h];exact i.stackSource
    stackOutput := by rw [addPStack h,z];exact p.space.away fit .p 144 (by decide)
    stackPool := g.stackPool
    stackOne := g.stackOne
    stackCode := g.stackCode
    outPool := g.outPool
    outOne := g.outOne
    outCode := g.outCode
    readSource := g.readSource
    readPool := g.readPool
    readOne := g.readOne
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    aligned := g.aligned
    alignedReturn := g.alignedReturn
    alignedSource := i.aligned
    alignedOutput := by rw [z];exact v.aligned .p
    canonical := i.canonical
    modulusMatches := g.modulusMatches
    oneMatches := g.oneMatches
    inverseMatches := g.inverseMatches
    alignedCode := g.alignedCode
    curveFirst := by unfold Crypto.BlsG1Add.Standard.ARM64.firstPoint;rw [x];exact curves.1
    curveSecond := by unfold Crypto.BlsG1Add.Standard.ARM64.secondPoint;rw [y];exact curves.2 }

#print axioms addPCall

#print axioms addPArgs
#print axioms addPStack

end Crypto.Kzg.VerifyImpl.ARM64.Stages
