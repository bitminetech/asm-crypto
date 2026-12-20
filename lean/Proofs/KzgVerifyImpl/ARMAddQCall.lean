import Proofs.KzgVerifyImpl.ARMJoin
import Proofs.KzgVerifyImpl.TwistInputs
import Proofs.BlsG2Add.ARMResources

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

open Crypto.BlsG2Add.ARM64
open Crypto.BlsG2Add (source)
open Crypto.BlsG2Double (pointRegion readPoint pointValue)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.FrMul (pack)

def addQBase (base : Address) := base + BitVec.ofInt 64 CallSite.addQ.delta

theorem addQArgs (h : Launched l arg base a s .addQ) :
    s.readReg64 .x0 = l.setup ∧ s.readReg64 .x1 = l.work ∧ s.readReg64 .x2 = l.q := h.regs.actual

theorem addQStack (h : Launched l arg base a s .addQ) :
    Crypto.BlsG2Add.ARM64.stackRegion s = Crypto.HMACSHA256.stackRegion (stack a).child 2048 := by
  unfold Crypto.BlsG2Add.ARM64.stackRegion
  rw [h.regs.sp]
  rfl

structure AddQSite (base : Address) (cpu : State) : Prop where
  code : Crypto.BlsG2Add.ARM64.ImagesLoaded base cpu
  codeValid : ∀ image, (Crypto.BlsG2Add.ARM64.imageRegion base image).Valid
  poolValid : (Crypto.BlsG2Add.ARM64.constantPool base).Valid
  squaredValid : (squaredPool base).Valid
  stackPool : (Crypto.BlsG2Add.ARM64.stackRegion cpu).Disjoint (Crypto.BlsG2Add.ARM64.constantPool base)
  stackSquared : (Crypto.BlsG2Add.ARM64.stackRegion cpu).Disjoint (squaredPool base)
  stackCode : ∀ image, (Crypto.BlsG2Add.ARM64.stackRegion cpu).Disjoint (Crypto.BlsG2Add.ARM64.imageRegion base image)
  outPool : (pointRegion (Crypto.BlsG2Add.ARM64.layout cpu).destination).Disjoint (Crypto.BlsG2Add.ARM64.constantPool base)
  outSquared : (pointRegion (Crypto.BlsG2Add.ARM64.layout cpu).destination).Disjoint (squaredPool base)
  outCode : ∀ image, (pointRegion (Crypto.BlsG2Add.ARM64.layout cpu).destination).Disjoint (Crypto.BlsG2Add.ARM64.imageRegion base image)
  readSource : ∀ side p, (pointRegion (source (Crypto.BlsG2Add.ARM64.layout cpu) side)).Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ p, (Crypto.BlsG2Add.ARM64.constantPool base).Contains p → cpu.mem.canRead p 1 = true
  readSquared : ∀ p, (squaredPool base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (Crypto.BlsG2Add.ARM64.stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (Crypto.BlsG2Add.ARM64.stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (pointRegion (Crypto.BlsG2Add.ARM64.layout cpu).destination).Contains p → cpu.mem.canWrite p 1 = true
  aligned : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  modulusMatches : readWords cpu.mem (Crypto.BlsG2Add.ARM64.constantPool base).base = modulusWords
  inverseMatches : cpu.mem.read64 ((Crypto.BlsG2Add.ARM64.constantPool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squaredMatches : pack (BlsFp2Mul.ARM64.readWords cpu.mem (squaredPool base).base 12) = BlsFpNeg.modulus * BlsFpNeg.modulus
  alignedBase : base.toNat % 8 = 0
  squarePoolValid : ∀ operation, (squarePool base operation).Valid
  stackSquarePool : ∀ operation, (Crypto.BlsG2Add.ARM64.stackRegion cpu).Disjoint (squarePool base operation)
  outSquarePool : ∀ operation, (pointRegion (Crypto.BlsG2Add.ARM64.layout cpu).destination).Disjoint (squarePool base operation)
  readSquarePool : ∀ operation p, (squarePool base operation).Contains p → cpu.mem.canRead p 1 = true
  squareModuli : ∀ operation, readWords cpu.mem (squarePool base operation).base = modulusWords
  squareInverse : cpu.mem.read64 ((squarePool base .multiply).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneValid : (Crypto.BlsG2Add.ARM64.oneRegion base).Valid
  stackOne : (Crypto.BlsG2Add.ARM64.stackRegion cpu).Disjoint (Crypto.BlsG2Add.ARM64.oneRegion base)
  outOne : (pointRegion (Crypto.BlsG2Add.ARM64.layout cpu).destination).Disjoint (Crypto.BlsG2Add.ARM64.oneRegion base)
  readOne : ∀ p, (Crypto.BlsG2Add.ARM64.oneRegion base).Contains p → cpu.mem.canRead p 1 = true
  oneMatches : (readWords cpu.mem (Crypto.BlsG2Add.ARM64.oneRegion base).base).value = 2^384 % modulus

def addQCall (p : Entry l arg base a) (h : Launched l arg base a s .addQ) (g : AddQSite (addQBase base) s) :
    Crypto.BlsG2Add.ARM64.Resources (addQBase base) := by
  have v := p.space.layout
  have x : (Crypto.BlsG2Add.ARM64.layout s).first = l.setup := (addQArgs h).1
  have y : (Crypto.BlsG2Add.ARM64.layout s).second = l.work := (addQArgs h).2.1
  have z : (Crypto.BlsG2Add.ARM64.layout s).destination = l.q := (addQArgs h).2.2
  have fit : 2048 ≤ (stack a).depth := by change 2048 ≤ 3856;decide
  have i := AfterMulQ.inputs h.data p.space fit (Crypto.BlsG2Add.ARM64.layout s) x y z
  exact {
    cpu := s
    pc := h.regs.pc
    live := h.regs.live
    code := g.code
    codeValid := g.codeValid
    poolValid := g.poolValid
    squaredValid := g.squaredValid
    stackValid := by rw [addQStack h];exact Stack.child_valid p.space.room fit
    sourceValid := i.sourceValid
    outputValid := by rw [z];exact v.extent .q
    disjoint := i.disjoint
    stackSource := by rw [addQStack h];exact i.stackSource
    stackOutput := by rw [addQStack h,z];exact p.space.away fit .q 288 (by decide)
    stackPool := g.stackPool
    stackSquared := g.stackSquared
    stackCode := g.stackCode
    outPool := g.outPool
    outSquared := g.outSquared
    outCode := g.outCode
    readSource := g.readSource
    readPool := g.readPool
    readSquared := g.readSquared
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    aligned := g.aligned
    alignedReturn := g.alignedReturn
    alignedSource := i.aligned
    alignedOutput := by rw [z];exact v.aligned .q
    canonical := i.canonical
    modulusMatches := g.modulusMatches
    inverseMatches := g.inverseMatches
    squaredMatches := g.squaredMatches
    alignedBase := g.alignedBase
    squarePoolValid := g.squarePoolValid
    stackSquarePool := g.stackSquarePool
    outSquarePool := g.outSquarePool
    readSquarePool := g.readSquarePool
    squareModuli := g.squareModuli
    squareInverse := g.squareInverse
    oneValid := g.oneValid
    stackOne := g.stackOne
    outOne := g.outOne
    readOne := g.readOne
    oneMatches := g.oneMatches }

#print axioms addQCall

#print axioms addQArgs
#print axioms addQStack

end Crypto.Kzg.VerifyImpl.ARM64.Stages
