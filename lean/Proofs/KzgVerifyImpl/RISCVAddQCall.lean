import Proofs.KzgVerifyImpl.RISCVJoin
import Proofs.KzgVerifyImpl.TwistInputs
import Proofs.BlsG2Add.RISCVResources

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

open Crypto.BlsG2Add.RISCV64
open Crypto.BlsG2Add (source)
open Crypto.BlsG2Double (pointRegion readPoint pointValue)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)


def addQBase (base : Addr) := base + BitVec.ofInt 64 CallSite.addQ.delta

theorem addQArgs (h : Launched l arg base a s .addQ) :
    s.reg 10#5 = l.setup ∧ s.reg 11#5 = l.work ∧ s.reg 12#5 = l.q := h.regs.actual

theorem addQStack (h : Launched l arg base a s .addQ) :
    Crypto.BlsG2Add.RISCV64.stackRegion s = Crypto.HMACSHA256.stackRegion (stack a).child 2064 := by
  unfold Crypto.BlsG2Add.RISCV64.stackRegion Crypto.BlsG2Add.RISCV64.stack
  rw [show s.reg 2 = (stack a).child from h.regs.sp]
  rfl

structure AddQSite (cpu : CPU) : Prop where
  placed : Crypto.BlsG2Add.RISCV64.Placed cpu cpu
  poolValid : (Crypto.BlsG2Add.RISCV64.poolRegion cpu).Valid
  codeValid : ∀ r, (Crypto.BlsG2Add.RISCV64.extent cpu r).Valid
  arithmeticValid : ∀ op, (arithmeticPool cpu op).Valid
  stackArithmetic : ∀ op, (Crypto.BlsG2Add.RISCV64.stackRegion cpu).Disjoint (arithmeticPool cpu op)
  outArithmetic : ∀ op, (pointRegion (Crypto.BlsG2Add.RISCV64.layout cpu).destination).Disjoint (arithmeticPool cpu op)
  readArithmetic : ∀ op, Crypto.BlsG2Add.RISCV64.ReadWindow (arithmeticPool cpu op) cpu.mem
  arithmeticModulus : ∀ op, readWords cpu.mem (arithmeticPool cpu op).base = modulusWords
  stackPool : (Crypto.BlsG2Add.RISCV64.stackRegion cpu).Disjoint (Crypto.BlsG2Add.RISCV64.poolRegion cpu)
  stackCode : ∀ r, (Crypto.BlsG2Add.RISCV64.stackRegion cpu).Disjoint (Crypto.BlsG2Add.RISCV64.extent cpu r)
  outPool : (pointRegion (Crypto.BlsG2Add.RISCV64.layout cpu).destination).Disjoint (Crypto.BlsG2Add.RISCV64.poolRegion cpu)
  outCode : ∀ r, (pointRegion (Crypto.BlsG2Add.RISCV64.layout cpu).destination).Disjoint (Crypto.BlsG2Add.RISCV64.extent cpu r)
  readSource : ∀ side, Crypto.BlsG2Add.RISCV64.ReadWindow (pointRegion (source (Crypto.BlsG2Add.RISCV64.layout cpu) side)) cpu.mem
  readStack : Crypto.BlsG2Add.RISCV64.ReadWindow (Crypto.BlsG2Add.RISCV64.stackRegion cpu) cpu.mem
  readPool : Crypto.BlsG2Add.RISCV64.ReadWindow (Crypto.BlsG2Add.RISCV64.poolRegion cpu) cpu.mem
  writeStack : Crypto.BlsG2Add.RISCV64.WriteWindow (Crypto.BlsG2Add.RISCV64.stackRegion cpu) cpu.mem
  writeOutput : Crypto.BlsG2Add.RISCV64.WriteWindow (pointRegion (Crypto.BlsG2Add.RISCV64.layout cpu).destination) cpu.mem
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  oneValid : (Crypto.BlsG2Add.RISCV64.oneRegion cpu).Valid
  readOne : Crypto.BlsG2Add.RISCV64.ReadWindow (Crypto.BlsG2Add.RISCV64.oneRegion cpu) cpu.mem
  stackOne : (Crypto.BlsG2Add.RISCV64.stackRegion cpu).Disjoint (Crypto.BlsG2Add.RISCV64.oneRegion cpu)
  outOne : (pointRegion (Crypto.BlsG2Add.RISCV64.layout cpu).destination).Disjoint (Crypto.BlsG2Add.RISCV64.oneRegion cpu)
  oneMatches : (readWords cpu.mem (Crypto.BlsG2Add.RISCV64.oneRegion cpu).base).value = 2^384%modulus
  modulusMatches : readWords cpu.mem (Crypto.BlsG2Add.RISCV64.poolRegion cpu).base = modulusWords
  inverseMatches : cpu.mem.read64 ((Crypto.BlsG2Add.RISCV64.poolRegion cpu).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def addQCall (p : Entry l arg base a) (h : Launched l arg base a s .addQ) (g : AddQSite s) :
    Crypto.BlsG2Add.RISCV64.Resources (addQBase base) := by
  have v := p.space.layout
  have x : (Crypto.BlsG2Add.RISCV64.layout s).first = l.setup := (addQArgs h).1
  have y : (Crypto.BlsG2Add.RISCV64.layout s).second = l.work := (addQArgs h).2.1
  have z : (Crypto.BlsG2Add.RISCV64.layout s).destination = l.q := (addQArgs h).2.2
  have fit : 2064 ≤ (stack a).depth := by change 2064 ≤ 3952;decide
  have i := AfterMulQ.inputs h.data p.space fit (Crypto.BlsG2Add.RISCV64.layout s) x y z
  exact {
    cpu := s
    pc := h.regs.pc
    placed := g.placed
    sourceValid := i.sourceValid
    outputValid := by rw [z];exact v.extent .q
    stackValid := by rw [addQStack h];exact Stack.child_valid p.space.room fit
    poolValid := g.poolValid
    codeValid := g.codeValid
    arithmeticValid := g.arithmeticValid
    stackArithmetic := g.stackArithmetic
    outArithmetic := g.outArithmetic
    readArithmetic := g.readArithmetic
    arithmeticModulus := g.arithmeticModulus
    stackSource := by rw [addQStack h];exact i.stackSource
    stackOutput := by rw [addQStack h,z];exact p.space.away fit .q 288 (by decide)
    stackPool := g.stackPool
    stackCode := g.stackCode
    outPool := g.outPool
    outCode := g.outCode
    disjoint := i.disjoint
    readSource := g.readSource
    readStack := g.readStack
    readPool := g.readPool
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    stackAligned := g.stackAligned
    returnAligned := g.returnAligned
    sourceAligned := i.aligned
    outputAligned := by rw [z];exact v.aligned .q
    canonical := i.canonical
    oneValid := g.oneValid
    readOne := g.readOne
    stackOne := g.stackOne
    outOne := g.outOne
    oneMatches := g.oneMatches
    modulusMatches := g.modulusMatches
    inverseMatches := g.inverseMatches }

#print axioms addQCall

#print axioms addQArgs
#print axioms addQStack

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
