import Proofs.KzgVerifyImpl.RISCVJoin
import Proofs.KzgVerifyImpl.PointSteps
import Proofs.BlsG2Mul.RISCVStandardResources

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

open Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG2Add.RISCV64 (ReadWindow WriteWindow)

def mulQBase (base : Addr) := base + BitVec.ofInt 64 CallSite.mulQ.delta

theorem mulQArgs (h : Launched l arg base a s .mulQ) :
    s.reg 10#5 = l.q ∧ s.reg 11#5 = l.scalar ∧ s.reg 12#5 = l.work := h.regs.actual

theorem mulQStack (h : Launched l arg base a s .mulQ) :
    Crypto.BlsG2Mul.Standard.RISCV64.stackRegion s = Crypto.HMACSHA256.stackRegion (stack a).child 2752 := by
  unfold Crypto.BlsG2Mul.Standard.RISCV64.stackRegion
  rw [show s.reg 2 = (stack a).child from h.regs.sp]
  rfl

structure MulQSite (cpu : CPU) : Prop where
  placed : Crypto.BlsG2Mul.Standard.RISCV64.Placed cpu cpu
  poolValid : (Crypto.BlsG2Mul.Standard.RISCV64.poolRegion cpu).Valid
  codeValid : ∀ r, (Crypto.BlsG2Mul.Standard.RISCV64.extent cpu r).Valid
  arithmeticValid : ∀ op, (Crypto.BlsG2Mul.Standard.RISCV64.arithmeticPool cpu op).Valid
  stackArithmetic : ∀ op, (Crypto.BlsG2Mul.Standard.RISCV64.stackRegion cpu).Disjoint (Crypto.BlsG2Mul.Standard.RISCV64.arithmeticPool cpu op)
  outArithmetic : ∀ op, (pointRegion (Crypto.BlsG2Mul.Standard.RISCV64.output cpu)).Disjoint (Crypto.BlsG2Mul.Standard.RISCV64.arithmeticPool cpu op)
  readArithmetic : ∀ op, ReadWindow (Crypto.BlsG2Mul.Standard.RISCV64.arithmeticPool cpu op) cpu.mem
  arithmeticModulus : ∀ op, readWords cpu.mem (Crypto.BlsG2Mul.Standard.RISCV64.arithmeticPool cpu op).base = modulusWords
  stackPool : (Crypto.BlsG2Mul.Standard.RISCV64.stackRegion cpu).Disjoint (Crypto.BlsG2Mul.Standard.RISCV64.poolRegion cpu)
  stackCode : ∀ r, (Crypto.BlsG2Mul.Standard.RISCV64.stackRegion cpu).Disjoint (Crypto.BlsG2Mul.Standard.RISCV64.extent cpu r)
  outPool : (pointRegion (Crypto.BlsG2Mul.Standard.RISCV64.output cpu)).Disjoint (Crypto.BlsG2Mul.Standard.RISCV64.poolRegion cpu)
  outCode : ∀ r, (pointRegion (Crypto.BlsG2Mul.Standard.RISCV64.output cpu)).Disjoint (Crypto.BlsG2Mul.Standard.RISCV64.extent cpu r)
  readSource : ReadWindow (pointRegion (Crypto.BlsG2Mul.Standard.RISCV64.point cpu)) cpu.mem
  readStack : ReadWindow (Crypto.BlsG2Mul.Standard.RISCV64.stackRegion cpu) cpu.mem
  readPool : ReadWindow (Crypto.BlsG2Mul.Standard.RISCV64.poolRegion cpu) cpu.mem
  writeStack : WriteWindow (Crypto.BlsG2Mul.Standard.RISCV64.stackRegion cpu) cpu.mem
  writeOutput : WriteWindow (pointRegion (Crypto.BlsG2Mul.Standard.RISCV64.output cpu)) cpu.mem
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  padding : Crypto.BlsG2Mul.Standard.RISCV64.Padding cpu cpu
  readOutput : ReadWindow (pointRegion (Crypto.BlsG2Mul.Standard.RISCV64.output cpu)) cpu.mem
  readScalar : ReadWindow (Crypto.BlsG2Mul.Standard.RISCV64.scalarRegion cpu) cpu.mem
  infinityValid : (infinityRegion cpu).Valid
  readInfinity : ReadWindow (infinityRegion cpu) cpu.mem
  stackInfinity : (Crypto.BlsG2Mul.Standard.RISCV64.stackRegion cpu).Disjoint (infinityRegion cpu)
  outInfinity : (pointRegion (Crypto.BlsG2Mul.Standard.RISCV64.output cpu)).Disjoint (infinityRegion cpu)
  infinityAligned : (infinityRegion cpu).base.toNat % 8 = 0
  literal : InfinityModelLoaded cpu.mem (infinityRegion cpu).base
  oneValid : (Crypto.BlsG2Mul.Standard.RISCV64.oneRegion cpu).Valid
  readOne : ReadWindow (Crypto.BlsG2Mul.Standard.RISCV64.oneRegion cpu) cpu.mem
  stackOne : (Crypto.BlsG2Mul.Standard.RISCV64.stackRegion cpu).Disjoint (Crypto.BlsG2Mul.Standard.RISCV64.oneRegion cpu)
  outOne : (pointRegion (Crypto.BlsG2Mul.Standard.RISCV64.output cpu)).Disjoint (Crypto.BlsG2Mul.Standard.RISCV64.oneRegion cpu)
  oneMatches : (readWords cpu.mem (Crypto.BlsG2Mul.Standard.RISCV64.oneRegion cpu).base).value = 2^384%modulus
  modulusMatches : readWords cpu.mem (Crypto.BlsG2Mul.Standard.RISCV64.poolRegion cpu).base = modulusWords
  inverseMatches : cpu.mem.read64 ((Crypto.BlsG2Mul.Standard.RISCV64.poolRegion cpu).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def mulQCall (p : Entry l arg base a) (h : Launched l arg base a s .mulQ)
    (g : MulQSite s) :
    Crypto.BlsG2Mul.Standard.RISCV64.Resources (mulQBase base) := by
  have v := p.space.layout
  have d : AfterGenQ l (memory s) arg := h.data
  have fit : 2752 ≤ (stack a).depth := by change 2752 ≤ 3952;decide
  have src : Crypto.BlsG2Mul.Standard.RISCV64.point s = l.q := (mulQArgs h).1
  have key : Crypto.BlsG2Mul.Standard.RISCV64.scalarPtr s = l.scalar := (mulQArgs h).2.1
  have dst : Crypto.BlsG2Mul.Standard.RISCV64.output s = l.work := (mulQArgs h).2.2
  have exp : Crypto.BlsG2Mul.Standard.RISCV64.scalarRegion s = ⟨l.scalar,32⟩ := by unfold Crypto.BlsG2Mul.Standard.RISCV64.scalarRegion;rw [key]
  exact {
    cpu := s
    pc := h.regs.pc
    placed := g.placed
    sourceValid := by rw [src];exact v.extent .q
    outputValid := by rw [dst];exact (v.headSlot .work 288 (by decide)).1
    stackValid := by rw [mulQStack h];exact Stack.child_valid p.space.room fit
    poolValid := g.poolValid
    codeValid := g.codeValid
    arithmeticValid := g.arithmeticValid
    stackArithmetic := g.stackArithmetic
    outArithmetic := g.outArithmetic
    readArithmetic := g.readArithmetic
    arithmeticModulus := g.arithmeticModulus
    stackSource := by rw [mulQStack h,src];exact p.space.away fit .q 288 (by decide)
    stackOutput := by rw [mulQStack h,dst];exact p.space.away fit .work 288 (by decide)
    stackPool := g.stackPool
    stackCode := g.stackCode
    outPool := g.outPool
    outCode := g.outCode
    disjoint := by rw [dst,src];exact v.splitHeads .work .q 288 288 (by decide) (by decide) (by decide)
    readSource := g.readSource
    readStack := g.readStack
    readPool := g.readPool
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    stackAligned := g.stackAligned
    returnAligned := g.returnAligned
    sourceAligned := by rw [src];exact v.aligned .q
    outputAligned := by rw [dst];exact v.aligned .work
    canonical := by rw [src];exact d.generator.canonical
    padding := g.padding
    readOutput := g.readOutput
    scalarValid := by rw [exp];exact v.extent .scalar
    stackScalar := by rw [mulQStack h,exp];exact p.space.away fit .scalar 32 (by decide)
    outScalar := by rw [dst,exp];exact v.splitHeads .work .scalar 288 32 (by decide) (by decide) (by decide)
    scalarAligned := by rw [key];exact v.aligned .scalar
    readScalar := g.readScalar
    infinityValid := g.infinityValid
    readInfinity := g.readInfinity
    stackInfinity := g.stackInfinity
    outInfinity := g.outInfinity
    infinityAligned := g.infinityAligned
    literal := g.literal
    oneValid := g.oneValid
    readOne := g.readOne
    stackOne := g.stackOne
    outOne := g.outOne
    oneMatches := g.oneMatches
    modulusMatches := g.modulusMatches
    inverseMatches := g.inverseMatches }

#print axioms mulQCall

#print axioms mulQArgs
#print axioms mulQStack

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
