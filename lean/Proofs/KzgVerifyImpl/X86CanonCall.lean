import Proofs.KzgVerifyImpl.X86NegResult
import Proofs.KzgVerifyImpl.Canonical
import Proofs.KzgFrCanonical.X86Call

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

open Crypto.Kzg.FrCanonical.X86_64
open Crypto.Kzg.FrSub (modulus)
open Crypto.HMACSHA256 (stackRegion)

def canonSite (late : Bool) : CallSite := if late then .canonZ else .canonY
def canonBase (fast : Bool) (base : Val) := CallSite.canonY.target fast base

variable {late : Bool}

theorem canonOrigin (late : Bool) : origin (canonSite late) = negAfter late := by cases late <;> rfl

theorem Launched.canonArgs (h : Launched l arg fast base a s (canonSite late)) :
    s.regs.get .rdi = l.work ∧ s.regs.get .rsi = l.scalar := by
  have r := h.regs.actual
  cases late <;> exact r

theorem Launched.canonIO (h : Launched l arg fast base a s (canonSite late)) :
    inputRegion s = ⟨l.work,32⟩ ∧ outputRegion s = ⟨l.scalar,32⟩ := by
  rw [inputRegion,outputRegion,h.canonArgs.1,h.canonArgs.2]
  exact ⟨rfl,rfl⟩

theorem Launched.canonStack (h : Launched l arg fast base a s (canonSite late)) :
    ownedStack s = Crypto.HMACSHA256.stackRegion (stack a).child 136 := by
  unfold ownedStack wideStack Crypto.Kzg.FrCanonical.X86_64.stack
  rw [h.regs.sp]
  rfl

structure CanonSite (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  code : loaded Crypto.Kzg.FrCanonical.x86Instructions base cpu
  multiplyImage : Crypto.Kzg.FrMul.X86_64.loaded (multiplyBase base) cpu
  stackAlign : (Crypto.Kzg.FrCanonical.X86_64.stack cpu).toNat % 16 = 8
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  calleeValid : (multiplyCodeRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  stackConstants : (wideStack cpu).Disjoint (constantsRegion base)
  stackCode : (wideStack cpu).Disjoint (codeRegion base)
  stackCallee : (wideStack cpu).Disjoint (multiplyCodeRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputCallee : (outputRegion cpu).Disjoint (multiplyCodeRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  codeRights : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  calleeRights : ∀ p, (multiplyCodeRegion base).Contains p → canonical p = true ∧ authority.executable p
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (Crypto.Kzg.FrCanonical.X86_64.stack cpu)) = true
  modulusImage : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu (multiplyBase base)) = modulus
  inverseImage : Crypto.Kzg.FrMul.X86_64.constantWord cpu (multiplyBase base) 32 = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

def canonCall (p : Entry l arg base fast auth a) (h : Launched l arg fast base a s (canonSite late))
    (g : CanonSite (canonBase fast base) auth s) : Crypto.Kzg.FrCanonical.X86_64.Invocation (canonBase fast base) := by
  have src := h.canonIO.1
  have dst := h.canonIO.2
  have v := p.space.layout
  have fit : 136 ≤ (stack a).depth := by change 136 ≤ 3688; decide
  have stackOK : (wideStack s).Valid ∧ Within (wideStack s) (stack a).full := by
    unfold wideStack Crypto.Kzg.FrCanonical.X86_64.stack
    rw [h.regs.sp]
    exact childSpan p.space.room fit
  exact {
    cpu := s
    authority := auth
    pc := by cases late <;> exact h.regs.pc
    live := h.regs.live
    code := g.code
    multiplyImage := g.multiplyImage
    stackAlign := g.stackAlign
    inputAlign := by rw [src];exact v.aligned .work
    outputAlign := by rw [dst];exact v.aligned .scalar
    constantsAlign := g.constantsAlign
    stackValid := stackOK.1
    codeValid := g.codeValid
    calleeValid := g.calleeValid
    inputValid := by rw [src];exact v.negSpace.1
    outputValid := by rw [dst];exact v.scalarSpace.1
    constantsValid := g.constantsValid
    outputInput := by rw [src,dst];exact v.canonSeparate
    stackInput := by rw [src];exact p.space.stackSlice stackOK.2 .work v.negSpace.2
    stackOutput := by rw [dst];exact p.space.stackSlice stackOK.2 .scalar v.scalarSpace.2
    stackConstants := g.stackConstants
    stackCode := g.stackCode
    stackCallee := g.stackCallee
    outputCode := g.outputCode
    outputCallee := g.outputCallee
    outputConstants := g.outputConstants
    codeRights := g.codeRights
    calleeRights := g.calleeRights
    readInput := g.readInput
    readConstants := g.readConstants
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    returnCanonical := g.returnCanonical
    modulusImage := g.modulusImage
    inverseImage := g.inverseImage }

#print axioms canonCall

#print axioms canonOrigin
#print axioms Launched.canonArgs
#print axioms Launched.canonIO
#print axioms Launched.canonStack

end Crypto.Kzg.VerifyImpl.X86_64.Stages
