import Proofs.KzgVerifyImpl.X86Join
import Proofs.KzgVerifyImpl.PointSteps
import Proofs.BlsG2Mul.X86StandardResources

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

open Crypto.BlsG2Mul.Standard.X86_64
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

def mulQBase (fast : Bool) (base : Val) := CallSite.mulQ.target fast base

theorem mulQArgs (h : Launched l arg hasADX base a s .mulQ) :
    s.regs.get .rdi = l.q ∧ s.regs.get .rsi = l.scalar ∧ s.regs.get .rdx = l.work := h.regs.actual

theorem mulQStack (h : Launched l arg hasADX base a s .mulQ) :
    Crypto.BlsG2Mul.Standard.X86_64.stackRegion s = Crypto.HMACSHA256.stackRegion (stack a).child 2616 := by
  unfold Crypto.BlsG2Mul.Standard.X86_64.stackRegion
  rw [h.regs.sp]
  rfl

structure MulQSite (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  code : ∀ r : Crypto.BlsG2Mul.Standard.X86_64.FullImage, loaded r.bytes (r.addr cpu) cpu
  codeExtent : ∀ r, (Crypto.BlsG2Mul.Standard.X86_64.imageRegion cpu r).Valid
  executeCode : ∀ r : Crypto.BlsG2Mul.Standard.X86_64.FullImage, ∀ i < byteLength r.bytes,
    canonical (r.addr cpu + BitVec.ofNat 64 i) = true ∧ authority.executable (r.addr cpu + BitVec.ofNat 64 i)
  poolValid : (Crypto.BlsG2Mul.Standard.X86_64.poolRegion base).Valid
  arithmeticValid : ∀ op, (Crypto.BlsG2Mul.Standard.X86_64.arithmeticPool base op).Valid
  stackArithmetic : ∀ op, (Crypto.BlsG2Mul.Standard.X86_64.stackRegion cpu).Disjoint (Crypto.BlsG2Mul.Standard.X86_64.arithmeticPool base op)
  outArithmetic : ∀ op, (pointRegion (Crypto.BlsG2Mul.Standard.X86_64.output cpu)).Disjoint (Crypto.BlsG2Mul.Standard.X86_64.arithmeticPool base op)
  readArithmetic : ∀ op, Crypto.BlsG2Mul.Standard.X86_64.CanRead (Crypto.BlsG2Mul.Standard.X86_64.arithmeticPool base op) authority
  arithmeticModulus : ∀ op, readWords (byteView cpu.mem) (Crypto.BlsG2Mul.Standard.X86_64.arithmeticPool base op).base = modulusWords
  stackPool : (Crypto.BlsG2Mul.Standard.X86_64.stackRegion cpu).Disjoint (Crypto.BlsG2Mul.Standard.X86_64.poolRegion base)
  stackCode : ∀ r, (Crypto.BlsG2Mul.Standard.X86_64.stackRegion cpu).Disjoint (Crypto.BlsG2Mul.Standard.X86_64.imageRegion cpu r)
  outPool : (pointRegion (Crypto.BlsG2Mul.Standard.X86_64.output cpu)).Disjoint (Crypto.BlsG2Mul.Standard.X86_64.poolRegion base)
  outCode : ∀ r, (pointRegion (Crypto.BlsG2Mul.Standard.X86_64.output cpu)).Disjoint (Crypto.BlsG2Mul.Standard.X86_64.imageRegion cpu r)
  readSource : Crypto.BlsG2Mul.Standard.X86_64.CanRead (pointRegion (Crypto.BlsG2Mul.Standard.X86_64.point cpu)) authority
  readStack : Crypto.BlsG2Mul.Standard.X86_64.CanRead (Crypto.BlsG2Mul.Standard.X86_64.stackRegion cpu) authority
  readPool : Crypto.BlsG2Mul.Standard.X86_64.CanRead (Crypto.BlsG2Mul.Standard.X86_64.poolRegion base) authority
  readLink : Crypto.BlsG2Mul.Standard.X86_64.CanRead (Crypto.BlsG2Mul.Standard.X86_64.linkRegion cpu) authority
  writeStack : Crypto.BlsG2Mul.Standard.X86_64.CanWrite (Crypto.BlsG2Mul.Standard.X86_64.stackRegion cpu) authority
  writeOutput : Crypto.BlsG2Mul.Standard.X86_64.CanWrite (pointRegion (Crypto.BlsG2Mul.Standard.X86_64.output cpu)) authority
  alignedStack : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (Crypto.BlsG2Mul.Standard.X86_64.linkRegion cpu).base) = true
  readScalar : Crypto.BlsG2Mul.Standard.X86_64.CanRead (Crypto.BlsG2Mul.Standard.X86_64.scalarRegion cpu) authority
  readOutput : Crypto.BlsG2Mul.Standard.X86_64.CanRead (pointRegion (Crypto.BlsG2Mul.Standard.X86_64.output cpu)) authority
  doubleCanonical : canonical (Crypto.BlsG2Mul.Standard.X86_64.doubleBase base) = true
  addCanonical : canonical (Crypto.BlsG2Mul.Standard.X86_64.addBase base) = true
  afterDouble : canonical (base+344#64) = true
  afterAdd : canonical (base+745#64) = true
  afterFinal : canonical (base+1085#64) = true
  addCallee : ∀ stage ∈ BlsG2Add.projections ++ BlsG2Add.generic,
    canonical (BlsG2Add.X86_64.calleeAddress (Crypto.BlsG2Mul.Standard.X86_64.addBase base) stage) = true
  addDoubleReturn : canonical (Crypto.BlsG2Mul.Standard.X86_64.addBase base+1260#64) = true
  addResume : ∀ offset ∈ BlsG2Add.x86Calls, canonical (BlsG2Add.X86_64.resume (Crypto.BlsG2Mul.Standard.X86_64.addBase base) offset) = true
  doubleCallee : ∀ stage ∈ BlsG2Double.stages,
    canonical (BlsG2Double.X86_64.calleeAddress (Crypto.BlsG2Mul.Standard.X86_64.doubleBase base) stage) = true
  doubleResume : ∀ offset ∈ BlsG2Double.X86_64.selectedCalls,
    canonical (BlsG2Double.X86_64.resume (Crypto.BlsG2Mul.Standard.X86_64.doubleBase base) offset) = true
  modulusMatches : readWords (byteView cpu.mem) (Crypto.BlsG2Mul.Standard.X86_64.poolRegion base).base = modulusWords
  inverseMatches : cpu.mem.readSize .q ((Crypto.BlsG2Mul.Standard.X86_64.poolRegion base).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneValid : (Crypto.BlsG2Mul.Standard.X86_64.oneRegion base).Valid
  readOne : Crypto.BlsG2Mul.Standard.X86_64.CanRead (Crypto.BlsG2Mul.Standard.X86_64.oneRegion base) authority
  stackOne : (Crypto.BlsG2Mul.Standard.X86_64.stackRegion cpu).Disjoint (Crypto.BlsG2Mul.Standard.X86_64.oneRegion base)
  outOne : (pointRegion (Crypto.BlsG2Mul.Standard.X86_64.output cpu)).Disjoint (Crypto.BlsG2Mul.Standard.X86_64.oneRegion base)
  oneMatches : (readWords (byteView cpu.mem) (Crypto.BlsG2Mul.Standard.X86_64.oneRegion base).base).value = 2^384%modulus

def mulQCall (p : Entry l arg base hasADX auth a) (h : Launched l arg hasADX base a s .mulQ)
    (g : MulQSite (mulQBase hasADX base) auth s) :
    Crypto.BlsG2Mul.Standard.X86_64.Resources (mulQBase hasADX base) := by
  have v := p.space.layout
  have d : AfterGenQ l (memory s) arg := h.data
  have fit : 2616 ≤ (stack a).depth := by change 2616 ≤ 3688;decide
  have src : Crypto.BlsG2Mul.Standard.X86_64.point s = l.q := (mulQArgs h).1
  have key : Crypto.BlsG2Mul.Standard.X86_64.scalarPtr s = l.scalar := (mulQArgs h).2.1
  have dst : Crypto.BlsG2Mul.Standard.X86_64.output s = l.work := (mulQArgs h).2.2
  have exp : Crypto.BlsG2Mul.Standard.X86_64.scalarRegion s = ⟨l.scalar,32⟩ := by unfold Crypto.BlsG2Mul.Standard.X86_64.scalarRegion;rw [key]
  have link : Crypto.BlsG2Mul.Standard.X86_64.linkRegion s = (stack a).returnSlot := by
    unfold Crypto.BlsG2Mul.Standard.X86_64.linkRegion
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
    sourceValid := by rw [src];exact v.extent .q
    outputValid := by rw [dst];exact (v.headSlot .work 288 (by decide)).1
    stackValid := by rw [mulQStack h];exact Stack.child_valid p.space.room fit
    poolValid := g.poolValid
    linkValid := by rw [link];exact return_valid p.space.room
    arithmeticValid := g.arithmeticValid
    stackArithmetic := g.stackArithmetic
    outArithmetic := g.outArithmetic
    readArithmetic := g.readArithmetic
    arithmeticModulus := g.arithmeticModulus
    stackSource := by rw [mulQStack h,src];exact p.space.away fit .q 288 (by decide)
    stackOutput := by rw [mulQStack h,dst];exact p.space.away fit .work 288 (by decide)
    stackLink := by rw [link,mulQStack h];exact Stack.child_link p.space.room fit
    stackPool := g.stackPool
    stackCode := g.stackCode
    outLink := by rw [dst,link];exact p.space.linkAway .work 288 (by decide)
    outPool := g.outPool
    outCode := g.outCode
    disjoint := by rw [dst,src];exact v.splitHeads .work .q 288 288 (by decide) (by decide) (by decide)
    readSource := g.readSource
    readStack := g.readStack
    readPool := g.readPool
    readLink := g.readLink
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    alignedSource := by rw [src];exact v.aligned .q
    alignedOutput := by rw [dst];exact v.aligned .work
    alignedStack := g.alignedStack
    returnCanonical := g.returnCanonical
    scalarValid := by rw [exp];exact v.extent .scalar
    stackScalar := by rw [mulQStack h,exp];exact p.space.away fit .scalar 32 (by decide)
    outScalar := by rw [dst,exp];exact v.splitHeads .work .scalar 288 32 (by decide) (by decide) (by decide)
    readScalar := g.readScalar
    readOutput := g.readOutput
    alignedScalar := by rw [key];exact v.aligned .scalar
    canonicalInput := by rw [src];exact d.generator.canonical
    doubleCanonical := g.doubleCanonical
    addCanonical := g.addCanonical
    afterDouble := g.afterDouble
    afterAdd := g.afterAdd
    afterFinal := g.afterFinal
    addCallee := g.addCallee
    addDoubleReturn := g.addDoubleReturn
    addResume := g.addResume
    doubleCallee := g.doubleCallee
    doubleResume := g.doubleResume
    modulusMatches := g.modulusMatches
    inverseMatches := g.inverseMatches
    oneValid := g.oneValid
    readOne := g.readOne
    stackOne := g.stackOne
    outOne := g.outOne
    oneMatches := g.oneMatches }

#print axioms mulQCall

#print axioms mulQArgs
#print axioms mulQStack

end Crypto.Kzg.VerifyImpl.X86_64.Stages
