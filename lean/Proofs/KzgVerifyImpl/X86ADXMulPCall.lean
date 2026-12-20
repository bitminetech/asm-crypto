import Proofs.KzgVerifyImpl.X86Join
import Proofs.KzgVerifyImpl.PointSteps
import Proofs.BlsG1Mul.X86ADXAmbient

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

namespace ADX

open Crypto.BlsG1Mul.Standard.X86_64.ADX
open Crypto.BlsG1Double (pointRegion readPoint decode)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Mul.Standard.X86_64 (entryLink callerOwned stackAndLink)

def mulPBase (base : Val) := CallSite.mulP.target true base

theorem mulPArgs (h : Launched l arg true base a s .mulP) :
    s.regs.get .rdi = l.p ∧ s.regs.get .rsi = l.scalar ∧ s.regs.get .rdx = l.work := h.regs.actual

theorem mulPStack (h : Launched l arg true base a s .mulP) :
    callerOwned s = stackRegion (stack a).child 1880 := by
  unfold callerOwned
  rw [h.regs.sp]
  rfl

structure MulPSite (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  loaded : ∀ i, loaded ((Crypto.BlsG1Mul.Standard.X86_64.ADX.family base).bytes i) ((Crypto.BlsG1Mul.Standard.X86_64.ADX.family base).address i) cpu
  imageValid : ∀ i, (Crypto.BlsG1Mul.Standard.X86_64.ADX.imageRegion base i).Valid
  codeAccess : ∀ i j, j < byteLength ((Crypto.BlsG1Mul.Standard.X86_64.ADX.family base).bytes i) →
    canonical ((Crypto.BlsG1Mul.Standard.X86_64.ADX.family base).address i+BitVec.ofNat 64 j) = true ∧
      authority.executable ((Crypto.BlsG1Mul.Standard.X86_64.ADX.family base).address i+BitVec.ofNat 64 j)
  immutable : ∀ addr, Crypto.BlsG1Mul.Standard.X86_64.ADX.imageAt base addr ∨ literalAt base addr → ¬(scopeAt base cpu).exclusive addr
  doublePoolValid : ∀ op, (Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (doubleBase base) op).Valid
  addPoolValid : ∀ op, (Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (addBase base) op).Valid
  oneValid : (Crypto.BlsG1Add.Standard.X86_64.ADX.oneRegion (addBase base)).Valid
  literalRead : ∀ p, literalAt base p → canonical p = true ∧ authority.readable p
  doubleModulus : ∀ op, readWords (byteView cpu.mem) (Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (doubleBase base) op).base = modulusWords
  addModulus : ∀ op, readWords (byteView cpu.mem) (Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (addBase base) op).base = modulusWords
  doubleInverse : cpu.mem.readSize .q ((Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (doubleBase base) .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addInverse : cpu.mem.readSize .q ((Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (addBase base) .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  one : (readWords (byteView cpu.mem) (Crypto.BlsG1Add.Standard.X86_64.ADX.oneRegion (addBase base)).base).value = 2^384 % modulus
  stackRead : ∀ p, (callerOwned cpu).Contains p → canonical p = true ∧ authority.readable p
  stackWrite : ∀ p, (callerOwned cpu).Contains p → canonical p = true ∧ authority.writable p
  readLink : ∀ p, (entryLink cpu).Contains p → canonical p = true ∧ authority.readable p
  readPoint : ∀ p, (pointInput cpu).Contains p → canonical p = true ∧ authority.readable p
  readScalar : ∀ p, (scalarInput cpu).Contains p → canonical p = true ∧ authority.readable p
  writeOutput : ∀ p, (pointOutput cpu).Contains p → canonical p = true ∧ authority.writable p
  alignedSP : (cpu.regs.get .rsp).toNat % 16 = 8
  target : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  doubleTarget : canonical (doubleBase base) = true
  addTarget : canonical (addBase base) = true
  doubleCallee : ∀ stage ∈ Crypto.BlsG1Double.Standard.stages, canonical (Crypto.BlsG1Double.Standard.X86_64.ADX.callee (doubleBase base) stage) = true
  doubleResume : ∀ off ∈ Crypto.BlsG1Double.StandardImage.x86ADXCalls, canonical (Crypto.BlsG1Double.Standard.X86_64.ADX.resume (doubleBase base) off) = true
  addCallee : ∀ stage ∈ Crypto.BlsG1Add.Standard.stages, canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.callee (addBase base) stage) = true
  addResume : ∀ off ∈ Crypto.BlsG1Add.StandardImage.x86ADXCalls, canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (addBase base) off) = true
  addDouble : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.Image.address (addBase base) .double) = true
  addSelector : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.Image.address (addBase base) .selector) = true
  doubleReturn : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (addBase base) 792) = true
  selectorReturn : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (addBase base) 806) = true

def mulPCall (p : Entry l arg base true auth a) (h : Launched l arg true base a s .mulP) (g : MulPSite (mulPBase base) auth s) :
    Crypto.BlsG1Mul.Standard.X86_64.ADX.Call (mulPBase base) := by
  have v := p.space.layout
  have point := AfterGenP.valid h.data
  have x := (mulPArgs h).1
  have y := (mulPArgs h).2.1
  have z := (mulPArgs h).2.2
  have fit : 1880 ≤ (stack a).depth := by change 1880 ≤ 3688;decide
  have input : pointInput s = pointRegion l.p := by unfold pointInput;rw [x]
  have scalar : scalarInput s = ⟨l.scalar,32⟩ := by unfold scalarInput;rw [y]
  have output : pointOutput s = pointRegion l.work := by unfold pointOutput;rw [z]
  exact {
    cpu := s
    authority := auth
    pc := h.regs.pc
    live := h.regs.live
    loaded := g.loaded
    imageValid := g.imageValid
    codeAccess := g.codeAccess
    immutable := g.immutable
    doublePoolValid := g.doublePoolValid
    addPoolValid := g.addPoolValid
    oneValid := g.oneValid
    literalRead := g.literalRead
    doubleModulus := g.doubleModulus
    addModulus := g.addModulus
    doubleInverse := g.doubleInverse
    addInverse := g.addInverse
    one := g.one
    stackLinkValid := by unfold stackAndLink;rw [h.regs.sp];exact (childSpan p.space.room fit).1
    outputValid := by rw [output];exact (v.headSlot .work 144 (by decide)).1
    pointValid := by rw [input];exact v.extent .p
    scalarValid := by rw [scalar];exact v.extent .scalar
    stackOutput := by rw [mulPStack h,output];exact p.space.away fit .work 144 (by decide)
    stackPoint := by rw [mulPStack h,input];exact p.space.away fit .p 144 (by decide)
    stackScalar := by rw [mulPStack h,scalar];exact p.space.away fit .scalar 32 (by decide)
    outputLink := by rw [output];unfold entryLink;rw [h.regs.sp];exact p.space.linkAway .work 144 (by decide)
    outputPoint := by rw [output,input];exact v.splitHeads .work .p 144 144 (by decide) (by decide) (by decide)
    outputScalar := by rw [output,scalar];exact v.splitHeads .work .scalar 144 32 (by decide) (by decide) (by decide)
    stackRead := g.stackRead
    stackWrite := g.stackWrite
    readLink := g.readLink
    readPoint := g.readPoint
    readScalar := g.readScalar
    writeOutput := g.writeOutput
    alignedSP := g.alignedSP
    alignedOutput := by rw [z];exact v.aligned .work
    target := g.target
    doubleTarget := g.doubleTarget
    addTarget := g.addTarget
    doubleCallee := g.doubleCallee
    doubleResume := g.doubleResume
    addCallee := g.addCallee
    addResume := g.addResume
    addDouble := g.addDouble
    addSelector := g.addSelector
    doubleReturn := g.doubleReturn
    selectorReturn := g.selectorReturn
    canonicalInput := by rw [x];exact point.1
    curve := by rw [x];exact point.2 }

#print axioms mulPCall


#print axioms mulPArgs
#print axioms mulPStack

end ADX

end Crypto.Kzg.VerifyImpl.X86_64.Stages
