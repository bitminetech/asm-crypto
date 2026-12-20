import Proofs.KzgVerifyImpl.X86Join
import Proofs.KzgVerifyImpl.TwistInputs
import Proofs.BlsG2Add.X86Resources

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

open Crypto.BlsG2Add.X86_64
open Crypto.BlsG2Add (source)
open Crypto.BlsG2Double (pointRegion readPoint pointValue)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

def addQBase (fast : Bool) (base : Val) := CallSite.addQ.target fast base

theorem addQArgs (h : Launched l arg Crypto.BlsG2Double.X86_64.hasADX base a s .addQ) :
    s.regs.get .rdi = l.setup ∧ s.regs.get .rsi = l.work ∧ s.regs.get .rdx = l.q := h.regs.actual

theorem addQStack (h : Launched l arg Crypto.BlsG2Double.X86_64.hasADX base a s .addQ) :
    Crypto.BlsG2Add.X86_64.stackRegion s = Crypto.HMACSHA256.stackRegion (stack a).child 1976 := by
  unfold Crypto.BlsG2Add.X86_64.stackRegion
  rw [h.regs.sp]
  rfl

structure AddQSite (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  code : ∀ r : Crypto.BlsG2Add.X86_64.Image, loaded r.bytes (r.addr cpu) cpu
  codeExtent : ∀ r, (Crypto.BlsG2Add.X86_64.imageRegion cpu r).Valid
  executeCode : ∀ r : Crypto.BlsG2Add.X86_64.Image, ∀ i < byteLength r.bytes,
    canonical (r.addr cpu + BitVec.ofNat 64 i) = true ∧ authority.executable (r.addr cpu + BitVec.ofNat 64 i)
  poolValid : (Crypto.BlsG2Add.X86_64.poolRegion base).Valid
  arithmeticValid : ∀ op, (arithmeticPool base op).Valid
  stackArithmetic : ∀ op, (Crypto.BlsG2Add.X86_64.stackRegion cpu).Disjoint (arithmeticPool base op)
  outArithmetic : ∀ op, (pointRegion (Crypto.BlsG2Add.X86_64.layout cpu).destination).Disjoint (arithmeticPool base op)
  readArithmetic : ∀ op, Crypto.BlsG2Add.X86_64.CanRead (arithmeticPool base op) authority
  arithmeticModulus : ∀ op, readWords (byteView cpu.mem) (arithmeticPool base op).base = modulusWords
  stackPool : (Crypto.BlsG2Add.X86_64.stackRegion cpu).Disjoint (Crypto.BlsG2Add.X86_64.poolRegion base)
  stackCode : ∀ r, (Crypto.BlsG2Add.X86_64.stackRegion cpu).Disjoint (Crypto.BlsG2Add.X86_64.imageRegion cpu r)
  outPool : (pointRegion (Crypto.BlsG2Add.X86_64.layout cpu).destination).Disjoint (Crypto.BlsG2Add.X86_64.poolRegion base)
  outCode : ∀ r, (pointRegion (Crypto.BlsG2Add.X86_64.layout cpu).destination).Disjoint (Crypto.BlsG2Add.X86_64.imageRegion cpu r)
  readSource : ∀ side, Crypto.BlsG2Add.X86_64.CanRead (pointRegion (source (Crypto.BlsG2Add.X86_64.layout cpu) side)) authority
  readStack : Crypto.BlsG2Add.X86_64.CanRead (Crypto.BlsG2Add.X86_64.stackRegion cpu) authority
  readPool : Crypto.BlsG2Add.X86_64.CanRead (Crypto.BlsG2Add.X86_64.poolRegion base) authority
  readLink : Crypto.BlsG2Add.X86_64.CanRead (Crypto.BlsG2Add.X86_64.linkRegion cpu) authority
  writeStack : Crypto.BlsG2Add.X86_64.CanWrite (Crypto.BlsG2Add.X86_64.stackRegion cpu) authority
  writeOutput : Crypto.BlsG2Add.X86_64.CanWrite (pointRegion (Crypto.BlsG2Add.X86_64.layout cpu).destination) authority
  alignedStack : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (Crypto.BlsG2Add.X86_64.linkRegion cpu).base) = true
  calleeCanonical : ∀ stage ∈ Crypto.BlsG2Add.projections ++ Crypto.BlsG2Add.generic, canonical (Crypto.BlsG2Add.X86_64.calleeAddress base stage) = true
  doubleCanonical : canonical (base + BitVec.ofInt 64 Crypto.BlsG2Add.x86DoubleDelta) = true
  doubleReturnCanonical : canonical (base+1260#64) = true
  resumeCanonical : ∀ offset ∈ Crypto.BlsG2Add.x86Calls, canonical (Crypto.BlsG2Add.X86_64.resume base offset) = true
  modulusMatches : readWords (byteView cpu.mem) (Crypto.BlsG2Add.X86_64.poolRegion base).base = modulusWords
  inverseMatches : cpu.mem.readSize .q ((Crypto.BlsG2Add.X86_64.poolRegion base).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneValid : (Crypto.BlsG2Add.X86_64.oneRegion base).Valid
  readOne : Crypto.BlsG2Add.X86_64.CanRead (Crypto.BlsG2Add.X86_64.oneRegion base) authority
  stackOne : (Crypto.BlsG2Add.X86_64.stackRegion cpu).Disjoint (Crypto.BlsG2Add.X86_64.oneRegion base)
  outOne : (pointRegion (Crypto.BlsG2Add.X86_64.layout cpu).destination).Disjoint (Crypto.BlsG2Add.X86_64.oneRegion base)
  oneMatches : (readWords (byteView cpu.mem) (Crypto.BlsG2Add.X86_64.oneRegion base).base).value = 2^384%modulus

def addQCall (p : Entry l arg base Crypto.BlsG2Double.X86_64.hasADX auth a) (h : Launched l arg Crypto.BlsG2Double.X86_64.hasADX base a s .addQ) (g : AddQSite (addQBase Crypto.BlsG2Double.X86_64.hasADX base) auth s) :
    Crypto.BlsG2Add.X86_64.Resources (addQBase Crypto.BlsG2Double.X86_64.hasADX base) := by
  have v := p.space.layout
  have x : (Crypto.BlsG2Add.X86_64.layout s).first = l.setup := (addQArgs h).1
  have y : (Crypto.BlsG2Add.X86_64.layout s).second = l.work := (addQArgs h).2.1
  have z : (Crypto.BlsG2Add.X86_64.layout s).destination = l.q := (addQArgs h).2.2
  have fit : 1976 ≤ (stack a).depth := by change 1976 ≤ 3688;decide
  have i := AfterMulQ.inputs h.data p.space fit (Crypto.BlsG2Add.X86_64.layout s) x y z
  have link : Crypto.BlsG2Add.X86_64.linkRegion s = (stack a).returnSlot := by
    unfold Crypto.BlsG2Add.X86_64.linkRegion
    rw [h.regs.sp]
    rfl
  exact {
    cpu := s
    authority := auth
    pc := h.regs.pc
    live := h.regs.live
    code := g.code
    codeExtent := g.codeExtent
    executeCode := g.executeCode
    sourceValid := i.sourceValid
    outputValid := by rw [z];exact v.extent .q
    stackValid := by rw [addQStack h];exact Stack.child_valid p.space.room fit
    poolValid := g.poolValid
    linkValid := by rw [link];exact return_valid p.space.room
    arithmeticValid := g.arithmeticValid
    stackArithmetic := g.stackArithmetic
    outArithmetic := g.outArithmetic
    readArithmetic := g.readArithmetic
    arithmeticModulus := g.arithmeticModulus
    stackSource := by rw [addQStack h];exact i.stackSource
    stackOutput := by rw [addQStack h,z];exact p.space.away fit .q 288 (by decide)
    stackLink := by rw [addQStack h,link];exact Stack.child_link p.space.room fit
    stackPool := g.stackPool
    stackCode := g.stackCode
    outLink := by rw [z,link];exact p.space.linkAway .q 288 (by decide)
    outPool := g.outPool
    outCode := g.outCode
    disjoint := i.disjoint
    readSource := g.readSource
    readStack := g.readStack
    readPool := g.readPool
    readLink := g.readLink
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    alignedSource := i.aligned
    alignedOutput := by rw [z];exact v.aligned .q
    alignedStack := g.alignedStack
    returnCanonical := g.returnCanonical
    calleeCanonical := g.calleeCanonical
    doubleCanonical := g.doubleCanonical
    doubleReturnCanonical := g.doubleReturnCanonical
    resumeCanonical := g.resumeCanonical
    canonicalInput := i.canonical
    modulusMatches := g.modulusMatches
    inverseMatches := g.inverseMatches
    oneValid := g.oneValid
    readOne := g.readOne
    stackOne := g.stackOne
    outOne := g.outOne
    oneMatches := g.oneMatches }

#print axioms addQCall

#print axioms addQArgs
#print axioms addQStack

end Crypto.Kzg.VerifyImpl.X86_64.Stages
