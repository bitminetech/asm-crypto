import Proofs.KzgVerifyImpl.X86Join
import Proofs.KzgVerifyImpl.AddInputs
import Proofs.BlsG1Add.X86StandardAmbient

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

namespace Scalar

open Crypto.BlsG1Add.Standard.X86_64
open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsG1Double (readPoint decode coordinates pointValue pointRegion)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Add.X86_64 (layout)
open Crypto.Keccak256 (byteLength)

def addPBase (base : Val) := CallSite.addP.target false base

theorem addPArgs (h : Launched l arg false base a s .addP) :
    s.regs.get .rdi = l.area ∧ s.regs.get .rsi = l.work ∧ s.regs.get .rdx = l.p := h.regs.actual

theorem addPStack (h : Launched l arg false base a s .addP) :
    Crypto.BlsG1Add.Standard.X86_64.stackRegion s = Crypto.HMACSHA256.stackRegion (stack a).child 1384 := by
  unfold Crypto.BlsG1Add.Standard.X86_64.stackRegion
  rw [h.regs.sp]
  rfl

structure AddPSite (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  code : ∀ r : Crypto.BlsG1Add.Standard.X86_64.Image, loaded r.bytes (r.address base) cpu
  codeExtent : ∀ r, (Crypto.BlsG1Add.Standard.X86_64.imageRegion base r).Valid
  codeExecutable : ∀ (r : Crypto.BlsG1Add.Standard.X86_64.Image) j, j < byteLength r.bytes →
    canonical (r.address base + BitVec.ofNat 64 j) = true ∧ authority.executable (r.address base + BitVec.ofNat 64 j)
  poolValid : ∀ op, (Crypto.BlsG1Add.Standard.X86_64.poolRegion base op).Valid
  oneValid : (Crypto.BlsG1Add.Standard.X86_64.oneRegion base).Valid
  stackPool : ∀ op, (Crypto.BlsG1Add.Standard.X86_64.stackRegion cpu).Disjoint (Crypto.BlsG1Add.Standard.X86_64.poolRegion base op)
  stackOne : (Crypto.BlsG1Add.Standard.X86_64.stackRegion cpu).Disjoint (Crypto.BlsG1Add.Standard.X86_64.oneRegion base)
  stackCode : ∀ r, (Crypto.BlsG1Add.Standard.X86_64.stackRegion cpu).Disjoint (Crypto.BlsG1Add.Standard.X86_64.imageRegion base r)
  outPool : ∀ op, (pointRegion (Crypto.BlsG1Add.X86_64.layout cpu).destination).Disjoint (Crypto.BlsG1Add.Standard.X86_64.poolRegion base op)
  outOne : (pointRegion (Crypto.BlsG1Add.X86_64.layout cpu).destination).Disjoint (Crypto.BlsG1Add.Standard.X86_64.oneRegion base)
  outCode : ∀ r, (pointRegion (Crypto.BlsG1Add.X86_64.layout cpu).destination).Disjoint (Crypto.BlsG1Add.Standard.X86_64.imageRegion base r)
  readSource : ∀ second, Crypto.BlsG1Add.Standard.X86_64.CanRead (pointRegion (source (Crypto.BlsG1Add.X86_64.layout cpu) second)) authority
  readStack : Crypto.BlsG1Add.Standard.X86_64.CanRead (Crypto.BlsG1Add.Standard.X86_64.stackRegion cpu) authority
  readPool : ∀ op, Crypto.BlsG1Add.Standard.X86_64.CanRead (Crypto.BlsG1Add.Standard.X86_64.poolRegion base op) authority
  readOne : Crypto.BlsG1Add.Standard.X86_64.CanRead (Crypto.BlsG1Add.Standard.X86_64.oneRegion base) authority
  readLink : Crypto.BlsG1Add.Standard.X86_64.CanRead (Crypto.BlsG1Add.Standard.X86_64.linkRegion cpu) authority
  writeStack : Crypto.BlsG1Add.Standard.X86_64.CanWrite (Crypto.BlsG1Add.Standard.X86_64.stackRegion cpu) authority
  writeOutput : Crypto.BlsG1Add.Standard.X86_64.CanWrite (pointRegion (Crypto.BlsG1Add.X86_64.layout cpu).destination) authority
  alignedStack : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (Crypto.BlsG1Add.Standard.X86_64.linkRegion cpu).base) = true
  calleeCanonical : ∀ stage ∈ Crypto.BlsG1Add.Standard.stages, canonical (Crypto.BlsG1Add.Standard.X86_64.callee base stage) = true
  resumeCanonical : ∀ offset ∈ Crypto.BlsG1Add.StandardImage.x86Calls, canonical (Crypto.BlsG1Add.Standard.X86_64.resume base offset) = true
  oneMatches : (readWords (byteView cpu.mem) (Crypto.BlsG1Add.Standard.X86_64.oneRegion base).base).value = 2^384 % modulus
  doubleCanonical : canonical (Crypto.BlsG1Add.Standard.X86_64.Image.double.address base) = true
  selectorCanonical : canonical (Crypto.BlsG1Add.Standard.X86_64.Image.selector.address base) = true
  doubleResume : canonical (Crypto.BlsG1Add.Standard.X86_64.resume base 792) = true
  selectorResume : canonical (Crypto.BlsG1Add.Standard.X86_64.resume base 806) = true
  modulusMatches : ∀ op, readWords (byteView cpu.mem) (Crypto.BlsG1Add.Standard.X86_64.poolRegion base op).base = modulusWords
  inverseMatches : cpu.mem.readSize .q ((Crypto.BlsG1Add.Standard.X86_64.poolRegion base .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def addPCall (p : Entry l arg base false auth a) (h : Launched l arg false base a s .addP) (g : AddPSite (addPBase base) auth s) :
    Crypto.BlsG1Add.Standard.X86_64.Ambient.Call (addPBase base) := by
  have v := p.space.layout
  have curves := AfterMulP.curves h.data
  have x : (Crypto.BlsG1Add.X86_64.layout s).first = l.area := (addPArgs h).1
  have y : (Crypto.BlsG1Add.X86_64.layout s).second = l.work := (addPArgs h).2.1
  have z : (Crypto.BlsG1Add.X86_64.layout s).destination = l.p := (addPArgs h).2.2
  have fit : 1384 ≤ (stack a).depth := by change 1384 ≤ 3688;decide
  have i := AfterMulP.inputs h.data p.space fit (Crypto.BlsG1Add.X86_64.layout s) x y z
  have link : Crypto.BlsG1Add.Standard.X86_64.linkRegion s = (stack a).returnSlot := by
    unfold Crypto.BlsG1Add.Standard.X86_64.linkRegion
    rw [h.regs.sp]
    rfl
  exact {
    cpu := s
    authority := auth
    pc := h.regs.pc
    live := h.regs.live
    code := g.code
    codeExtent := g.codeExtent
    codeExecutable := g.codeExecutable
    sourceValid := i.sourceValid
    outputValid := by rw [z];exact v.extent .p
    stackValid := by rw [addPStack h];exact Stack.child_valid p.space.room fit
    poolValid := g.poolValid
    oneValid := g.oneValid
    linkValid := by rw [link];exact return_valid p.space.room
    stackSource := by rw [addPStack h];exact i.stackSource
    stackOutput := by rw [addPStack h,z];exact p.space.away fit .p 144 (by decide)
    stackLink := by rw [addPStack h,link];exact Stack.child_link p.space.room fit
    stackPool := g.stackPool
    stackOne := g.stackOne
    stackCode := g.stackCode
    outLink := by rw [z,link];exact p.space.linkAway .p 144 (by decide)
    outPool := g.outPool
    outOne := g.outOne
    outCode := g.outCode
    disjoint := i.disjoint
    readSource := g.readSource
    readStack := g.readStack
    readPool := g.readPool
    readOne := g.readOne
    readLink := g.readLink
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    alignedSource := i.aligned
    alignedOutput := by rw [z];exact v.aligned .p
    alignedStack := g.alignedStack
    returnCanonical := g.returnCanonical
    calleeCanonical := g.calleeCanonical
    resumeCanonical := g.resumeCanonical
    canonicalInput := i.canonical
    oneMatches := g.oneMatches
    doubleCanonical := g.doubleCanonical
    selectorCanonical := g.selectorCanonical
    doubleResume := g.doubleResume
    selectorResume := g.selectorResume
    modulusMatches := g.modulusMatches
    inverseMatches := g.inverseMatches
    curveFirst := by unfold Crypto.BlsG1Add.Standard.X86_64.firstPoint;rw [x];exact curves.1
    curveSecond := by unfold Crypto.BlsG1Add.Standard.X86_64.secondPoint;rw [y];exact curves.2 }

#print axioms addPCall


#print axioms addPArgs
#print axioms addPStack

end Scalar

end Crypto.Kzg.VerifyImpl.X86_64.Stages
