import Proofs.KzgVerifyImpl.RISCVJoin
import Proofs.KzgVerifyImpl.AddInputs
import Proofs.BlsG1Add.RISCVStandardAmbient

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

open Crypto.BlsG1Add.Standard.RISCV64
open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsG1Double (readPoint decode coordinates pointValue pointRegion)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)

def addPBase (base : Addr) := base + BitVec.ofInt 64 CallSite.addP.delta

theorem addPArgs (h : Launched l arg base a s .addP) :
    s.reg 10#5 = l.area ∧ s.reg 11#5 = l.work ∧ s.reg 12#5 = l.p := h.regs.actual

theorem addPStack (h : Launched l arg base a s .addP) :
    Crypto.BlsG1Add.Standard.RISCV64.stackRegion s = Crypto.HMACSHA256.stackRegion (stack a).child 1504 := by
  unfold Crypto.BlsG1Add.Standard.RISCV64.stackRegion
  rw [show s.reg 2 = (stack a).child from h.regs.sp]
  rfl

structure AddPSite (cpu : CPU) : Prop where
  placed : Crypto.BlsG1Add.Standard.RISCV64.Placed cpu cpu
  poolValid : ∀ op, (Crypto.BlsG1Add.Standard.RISCV64.poolRegion cpu op).Valid
  oneValid : (Crypto.BlsG1Add.Standard.RISCV64.oneRegion cpu).Valid
  codeValid : ∀ r, (Crypto.BlsG1Add.Standard.RISCV64.extent cpu r).Valid
  stackPool : ∀ op, (Crypto.BlsG1Add.Standard.RISCV64.stackRegion cpu).Disjoint (Crypto.BlsG1Add.Standard.RISCV64.poolRegion cpu op)
  stackOne : (Crypto.BlsG1Add.Standard.RISCV64.stackRegion cpu).Disjoint (Crypto.BlsG1Add.Standard.RISCV64.oneRegion cpu)
  stackCode : ∀ r, (Crypto.BlsG1Add.Standard.RISCV64.stackRegion cpu).Disjoint (Crypto.BlsG1Add.Standard.RISCV64.extent cpu r)
  outPool : ∀ op, (pointRegion (Crypto.BlsG1Add.Standard.RISCV64.layout cpu).destination).Disjoint (Crypto.BlsG1Add.Standard.RISCV64.poolRegion cpu op)
  outOne : (pointRegion (Crypto.BlsG1Add.Standard.RISCV64.layout cpu).destination).Disjoint (Crypto.BlsG1Add.Standard.RISCV64.oneRegion cpu)
  outCode : ∀ r, (pointRegion (Crypto.BlsG1Add.Standard.RISCV64.layout cpu).destination).Disjoint (Crypto.BlsG1Add.Standard.RISCV64.extent cpu r)
  readSource : ∀ second, Crypto.BlsG1Add.Standard.RISCV64.ReadWindow (pointRegion (source (Crypto.BlsG1Add.Standard.RISCV64.layout cpu) second)) cpu.mem
  readStack : Crypto.BlsG1Add.Standard.RISCV64.ReadWindow (Crypto.BlsG1Add.Standard.RISCV64.stackRegion cpu) cpu.mem
  readPool : ∀ op, Crypto.BlsG1Add.Standard.RISCV64.ReadWindow (Crypto.BlsG1Add.Standard.RISCV64.poolRegion cpu op) cpu.mem
  readOne : Crypto.BlsG1Add.Standard.RISCV64.ReadWindow (Crypto.BlsG1Add.Standard.RISCV64.oneRegion cpu) cpu.mem
  writeStack : Crypto.BlsG1Add.Standard.RISCV64.WriteWindow (Crypto.BlsG1Add.Standard.RISCV64.stackRegion cpu) cpu.mem
  writeOutput : Crypto.BlsG1Add.Standard.RISCV64.WriteWindow (pointRegion (Crypto.BlsG1Add.Standard.RISCV64.layout cpu).destination) cpu.mem
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  oneMatches : (readWords cpu.mem (Crypto.BlsG1Add.Standard.RISCV64.oneRegion cpu).base).value = 2^384 % modulus
  modulusMatches : ∀ op, readWords cpu.mem (Crypto.BlsG1Add.Standard.RISCV64.poolRegion cpu op).base = modulusWords
  inverseMatches : cpu.mem.read64 ((Crypto.BlsG1Add.Standard.RISCV64.poolRegion cpu .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def addPCall (p : Entry l arg base a) (h : Launched l arg base a s .addP) (g : AddPSite s) :
    Crypto.BlsG1Add.Standard.RISCV64.Ambient.Call (addPBase base) := by
  have v := p.space.layout
  have curves := AfterMulP.curves h.data
  have x : (Crypto.BlsG1Add.Standard.RISCV64.layout s).first = l.area := (addPArgs h).1
  have y : (Crypto.BlsG1Add.Standard.RISCV64.layout s).second = l.work := (addPArgs h).2.1
  have z : (Crypto.BlsG1Add.Standard.RISCV64.layout s).destination = l.p := (addPArgs h).2.2
  have fit : 1504 ≤ (stack a).depth := by change 1504 ≤ 3952;decide
  have i := AfterMulP.inputs h.data p.space fit (Crypto.BlsG1Add.Standard.RISCV64.layout s) x y z
  exact {
    cpu := s
    pc := h.regs.pc
    placed := g.placed
    sourceValid := i.sourceValid
    outputValid := by rw [z];exact v.extent .p
    stackValid := by rw [addPStack h];exact Stack.child_valid p.space.room fit
    poolValid := g.poolValid
    oneValid := g.oneValid
    codeValid := g.codeValid
    stackSource := by rw [addPStack h];exact i.stackSource
    stackOutput := by rw [addPStack h,z];exact p.space.away fit .p 144 (by decide)
    stackPool := g.stackPool
    stackOne := g.stackOne
    stackCode := g.stackCode
    outPool := g.outPool
    outOne := g.outOne
    outCode := g.outCode
    disjoint := i.disjoint
    readSource := g.readSource
    readStack := g.readStack
    readPool := g.readPool
    readOne := g.readOne
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    stackAligned := g.stackAligned
    returnAligned := g.returnAligned
    sourceAligned := i.aligned
    outputAligned := by rw [z];exact v.aligned .p
    canonical := i.canonical
    oneMatches := g.oneMatches
    modulusMatches := g.modulusMatches
    inverseMatches := g.inverseMatches
    curveFirst := by unfold Crypto.BlsG1Add.Standard.RISCV64.firstPoint;rw [x];exact curves.1
    curveSecond := by unfold Crypto.BlsG1Add.Standard.RISCV64.secondPoint;rw [y];exact curves.2 }

#print axioms addPCall

#print axioms addPArgs
#print axioms addPStack

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
