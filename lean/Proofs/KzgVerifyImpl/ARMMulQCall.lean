import Proofs.KzgVerifyImpl.ARMJoin
import Proofs.KzgVerifyImpl.PointSteps
import Proofs.BlsG2Mul.ARMResources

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

open Crypto.BlsG2Mul.ARM64
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsG2Add.ARM64 (constantPool squaredPool squarePool)

def mulQBase (base : Address) := base + BitVec.ofInt 64 CallSite.mulQ.delta

theorem mulQArgs (h : Launched l arg base a s .mulQ) :
    s.readReg64 .x0 = l.q ∧ s.readReg64 .x1 = l.scalar ∧ s.readReg64 .x2 = l.work := h.regs.actual

theorem mulQStack (h : Launched l arg base a s .mulQ) :
    Crypto.BlsG2Mul.ARM64.stackRegion s = Crypto.HMACSHA256.stackRegion (stack a).child 2720 := by
  unfold Crypto.BlsG2Mul.ARM64.stackRegion
  rw [h.regs.sp]
  rfl

structure MulQSite (base : Address) (cpu : State) : Prop where
  code : Crypto.BlsG2Mul.ARM64.ImagesLoaded base cpu
  codeValid : ∀ image, (Crypto.BlsG2Mul.ARM64.imageRegion base image).Valid
  poolValid : (constantPool (Crypto.BlsG2Mul.ARM64.addBase base)).Valid
  squaredValid : (squaredPool (Crypto.BlsG2Mul.ARM64.addBase base)).Valid
  stackPool : (Crypto.BlsG2Mul.ARM64.stackRegion cpu).Disjoint (constantPool (Crypto.BlsG2Mul.ARM64.addBase base))
  stackSquared : (Crypto.BlsG2Mul.ARM64.stackRegion cpu).Disjoint (squaredPool (Crypto.BlsG2Mul.ARM64.addBase base))
  stackCode : ∀ image, (Crypto.BlsG2Mul.ARM64.stackRegion cpu).Disjoint (Crypto.BlsG2Mul.ARM64.imageRegion base image)
  outPool : (pointRegion (Crypto.BlsG2Mul.ARM64.output cpu)).Disjoint (constantPool (Crypto.BlsG2Mul.ARM64.addBase base))
  outSquared : (pointRegion (Crypto.BlsG2Mul.ARM64.output cpu)).Disjoint (squaredPool (Crypto.BlsG2Mul.ARM64.addBase base))
  outCode : ∀ image, (pointRegion (Crypto.BlsG2Mul.ARM64.output cpu)).Disjoint (Crypto.BlsG2Mul.ARM64.imageRegion base image)
  readSource : ∀ p, (pointRegion (Crypto.BlsG2Mul.ARM64.point cpu)).Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ p, (constantPool (Crypto.BlsG2Mul.ARM64.addBase base)).Contains p → cpu.mem.canRead p 1 = true
  readSquared : ∀ p, (squaredPool (Crypto.BlsG2Mul.ARM64.addBase base)).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (Crypto.BlsG2Mul.ARM64.stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (Crypto.BlsG2Mul.ARM64.stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  readScalar : ∀ p, (Crypto.BlsG2Mul.ARM64.scalarRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readOutput : ∀ p, (pointRegion (Crypto.BlsG2Mul.ARM64.output cpu)).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (pointRegion (Crypto.BlsG2Mul.ARM64.output cpu)).Contains p → cpu.mem.canWrite p 1 = true
  aligned : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  modulusMatches : readWords cpu.mem (constantPool (Crypto.BlsG2Mul.ARM64.addBase base)).base = modulusWords
  inverseMatches : cpu.mem.read64 ((constantPool (Crypto.BlsG2Mul.ARM64.addBase base)).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squaredMatches : pack (BlsFp2Mul.ARM64.readWords cpu.mem (squaredPool (Crypto.BlsG2Mul.ARM64.addBase base)).base 12) = BlsFpNeg.modulus * BlsFpNeg.modulus
  alignedBase : base.toNat % 8 = 0
  squarePoolValid : ∀ operation, (squarePool (Crypto.BlsG2Mul.ARM64.addBase base) operation).Valid
  stackSquarePool : ∀ operation, (Crypto.BlsG2Mul.ARM64.stackRegion cpu).Disjoint (squarePool (Crypto.BlsG2Mul.ARM64.addBase base) operation)
  outSquarePool : ∀ operation, (pointRegion (Crypto.BlsG2Mul.ARM64.output cpu)).Disjoint (squarePool (Crypto.BlsG2Mul.ARM64.addBase base) operation)
  readSquarePool : ∀ operation p, (squarePool (Crypto.BlsG2Mul.ARM64.addBase base) operation).Contains p → cpu.mem.canRead p 1 = true
  squareModuli : ∀ operation, readWords cpu.mem (squarePool (Crypto.BlsG2Mul.ARM64.addBase base) operation).base = modulusWords
  squareInverse : cpu.mem.read64 ((squarePool (Crypto.BlsG2Mul.ARM64.addBase base) .multiply).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneValid : (Crypto.BlsG2Mul.ARM64.oneRegion base).Valid
  stackOne : (Crypto.BlsG2Mul.ARM64.stackRegion cpu).Disjoint (Crypto.BlsG2Mul.ARM64.oneRegion base)
  outOne : (pointRegion (Crypto.BlsG2Mul.ARM64.output cpu)).Disjoint (Crypto.BlsG2Mul.ARM64.oneRegion base)
  readOne : ∀ p, (Crypto.BlsG2Mul.ARM64.oneRegion base).Contains p → cpu.mem.canRead p 1 = true
  oneMatches : (readWords cpu.mem (Crypto.BlsG2Mul.ARM64.oneRegion base).base).value = 2^384 % modulus

def mulQCall (p : Entry l arg base a) (h : Launched l arg base a s .mulQ)
    (g : MulQSite (mulQBase base) s) :
    Crypto.BlsG2Mul.ARM64.Resources (mulQBase base) := by
  have v := p.space.layout
  have d : AfterGenQ l (memory s) arg := h.data
  have fit : 2720 ≤ (stack a).depth := by change 2720 ≤ 3856;decide
  have src : Crypto.BlsG2Mul.ARM64.point s = l.q := (mulQArgs h).1
  have key : Crypto.BlsG2Mul.ARM64.scalar s = l.scalar := (mulQArgs h).2.1
  have dst : Crypto.BlsG2Mul.ARM64.output s = l.work := (mulQArgs h).2.2
  have exp : Crypto.BlsG2Mul.ARM64.scalarRegion s = ⟨l.scalar,32⟩ := by unfold Crypto.BlsG2Mul.ARM64.scalarRegion;rw [key]
  exact {
    cpu := s
    pc := h.regs.pc
    live := h.regs.live
    code := g.code
    codeValid := g.codeValid
    poolValid := g.poolValid
    squaredValid := g.squaredValid
    stackValid := by rw [mulQStack h];exact Stack.child_valid p.space.room fit
    sourceValid := by rw [src];exact v.extent .q
    outputValid := by rw [dst];exact (v.headSlot .work 288 (by decide)).1
    disjoint := by rw [dst,src];exact v.splitHeads .work .q 288 288 (by decide) (by decide) (by decide)
    stackSource := by rw [mulQStack h,src];exact p.space.away fit .q 288 (by decide)
    stackOutput := by rw [mulQStack h,dst];exact p.space.away fit .work 288 (by decide)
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
    scalarValid := by rw [exp];exact v.extent .scalar
    stackScalar := by rw [mulQStack h,exp];exact p.space.away fit .scalar 32 (by decide)
    outScalar := by rw [dst,exp];exact v.splitHeads .work .scalar 288 32 (by decide) (by decide) (by decide)
    alignedScalar := by rw [key];exact v.aligned .scalar
    readScalar := g.readScalar
    readOutput := g.readOutput
    writeOutput := g.writeOutput
    aligned := g.aligned
    alignedReturn := g.alignedReturn
    alignedSource := by rw [src];exact v.aligned .q
    alignedOutput := by rw [dst];exact v.aligned .work
    canonical := by rw [src];exact d.generator.canonical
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

#print axioms mulQCall

#print axioms mulQArgs
#print axioms mulQStack

end Crypto.Kzg.VerifyImpl.ARM64.Stages
