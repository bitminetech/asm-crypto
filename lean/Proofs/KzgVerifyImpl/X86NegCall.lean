import Proofs.KzgVerifyImpl.X86Join
import Proofs.KzgVerifyImpl.X86Neg
import Proofs.KzgVerifyImpl.ScalarSlots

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

open Crypto.KzgFrNeg
open Crypto.KzgFrNeg.X86_64
open Crypto.KzgFrNeg.X86_64 (loaded)

def negSite (late : Bool) : CallSite := if late then .negZ else .negY
def negBase (fast : Bool) (base : Val) := CallSite.negY.target fast base

variable {late : Bool}

theorem Launched.negArgs (h : Launched l arg fast base a s (negSite late)) :
    inputAddr s = l.scalarInput late ∧ resultAddr s = l.work := by
  have r := h.regs.actual
  cases late <;> exact r

structure NegSite (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  code : Crypto.KzgFrNeg.X86_64.loaded Crypto.KzgFrNeg.x86Instructions base cpu
  stackAligned : (stackAddr cpu).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (stackAddr cpu)) = true
  codeExtent : (codeRegion base).Valid
  constantExtent : (constantRegion base).Valid
  constantMatch : memoryWords cpu (base + BitVec.ofNat 64 x86ModulusOffset) = modulusWords
  separatesCode : (fieldRegion (resultAddr cpu)).Disjoint (codeRegion base)
  separatesConstant : (fieldRegion (resultAddr cpu)).Disjoint (constantRegion base)
  codeAccess : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  constantAccess : ∀ p, (constantRegion base).Contains p → canonical p = true ∧ authority.readable p
  linkAccess : ∀ p, (stackRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  inputAccess : ∀ p, (fieldRegion (inputAddr cpu)).Contains p → canonical p = true ∧ authority.readable p
  writable : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → canonical p = true ∧ authority.writable p
  executableReadOnly : ∀ p, authority.executable p → ¬authority.writable p

def negCall (p : Entry l arg base fast auth a) (h : Launched l arg fast base a s (negSite late))
    (g : NegSite (negBase fast base) auth s) : Invocation (negBase fast base) := by
  have src := h.negArgs.1
  have dst := h.negArgs.2
  have v := p.space.layout
  have value := (h.data.operands.scalarInput late).range
  have linkFar : (⟨l.work,32⟩ : Region).Disjoint (stack a).returnSlot :=
    fun u hit => p.space.saved .work u ⟨Stack.link_in p.space.room u hit.2,v.negSpace.2 u hit.1⟩
  exact {
    cpu := s
    authority := auth
    pc := by cases late <;> exact h.regs.pc
    code := g.code
    live := h.regs.live
    stackAligned := g.stackAligned
    resultAligned := by rw [dst];exact v.aligned .work
    inputAligned := by rw [src];exact v.aligned (sourceSlot late)
    returnCanonical := g.returnCanonical
    codeExtent := g.codeExtent
    constantExtent := g.constantExtent
    constantMatch := g.constantMatch
    valid := by rw [Neg.words,src];exact value
    linkExtent := by rw [stackRegion,show stackAddr s = (stack a).child from h.regs.sp];exact return_valid p.space.room
    resultExtent := by rw [dst];exact v.negSpace.1
    inputExtent := by rw [src];exact (v.scalarInput late).1
    separatesCode := g.separatesCode
    separatesConstant := g.separatesConstant
    separatesLink := by rw [dst,stackRegion,show stackAddr s = (stack a).child from h.regs.sp];exact linkFar
    codeAccess := g.codeAccess
    constantAccess := g.constantAccess
    linkAccess := g.linkAccess
    inputAccess := g.inputAccess
    writable := g.writable
    separatesInput := by rw [dst,src];exact v.negSeparate late
    executableReadOnly := g.executableReadOnly }

#print axioms negCall

#print axioms Launched.negArgs

end Crypto.Kzg.VerifyImpl.X86_64.Stages
