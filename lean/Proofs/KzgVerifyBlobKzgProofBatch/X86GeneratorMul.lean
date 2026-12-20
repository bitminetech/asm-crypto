import Proofs.KzgVerifyImpl.X86ScalarMulPResult
import Proofs.KzgVerifyImpl.X86ADXMulPResult
import Proofs.KzgVerifyBlobKzgProofBatch.X86DeltaPrep

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.GeneratorMul
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.BlsG1Double (pointRegion readPoint decode)
open Crypto.Kzg.G1Fft (HasPoint)
open Crypto.BlsG1Mul.Standard.X86_64 (entryLink callerOwned stackAndLink)
def call : Dispatch.Call := (1335,"crypto_bls_g1_mul",-54864)
def target (ctx : Context) := Dispatch.target ctx.profile call ctx.base
def link (ctx : Context) := Dispatch.link 5 call ctx.base

variable {ctx : Context} {v : Input} {r : Region} {a : Batch} {i n cap : Nat} {s t : Cpu}

namespace Scalar
open Crypto.BlsG1Mul.Standard.X86_64
open Crypto.Kzg.VerifyImpl.X86_64.Stages.Scalar (MulPSite)

structure Site (ctx : Context) (r : Region) (s : Cpu) : Prop where
  pc : s.rip = target ctx
  ret : s.mem.readSize .q (PointArgs.sp s) = link ctx
  src : s.regs.get .rdi = (tmp r).base
  exp : s.regs.get .rsi = (Differences.scalar r).base
  dst : s.regs.get .rdx = (multiple r).base
  access : MulPSite (target ctx) ctx.auth s
  extent : (stackAndLink s).Valid
  away : (callerOwned s).Disjoint r
  linkFar : r.Disjoint (entryLink s)
  live : s.ms = none

def Site.child (h : Site ctx r s) (ready : Ready r cap n)
    (generator : HasPoint (byteView s.mem) (tmp r) EthLib.Cryptography.Bls.G1.generator) :
    Crypto.BlsG1Mul.Standard.X86_64.Call (target ctx) := by
  have gen := ready.usable 524784 144 (by decide) (by have := ready.space;omega)
  have sc := ready.usable 524320 32 (by decide) (by have := ready.space;omega)
  have out := ready.usable 524928 144 (by decide) (by have := ready.space;omega)
  have point : BlsG1Neg.Valid (readPoint (byteView s.mem) (tmp r).base) ∧
      BlsG1Double.onCurve (decode (readPoint (byteView s.mem) (tmp r).base)) :=
    ⟨generator.canonical,by rw [generator.value];exact generator.curve⟩
  have x := h.src
  have y := h.exp
  have z := h.dst
  have g := h.access
  have input : pointInput s = pointRegion (tmp r).base := by unfold pointInput;rw [x]
  have scalar : scalarInput s = ⟨(Differences.scalar r).base,32⟩ := by unfold scalarInput;rw [y]
  have output : pointOutput s = pointRegion (multiple r).base := by unfold pointOutput;rw [z]
  exact {
    cpu := s
    authority := ctx.auth
    pc := h.pc
    live := h.live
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
    stackLinkValid := h.extent
    outputValid := by rw [output];exact out.valid
    pointValid := by rw [input];exact gen.valid
    scalarValid := by rw [scalar];exact sc.valid
    stackOutput := by rw [output];exact fun q hit => h.away q ⟨hit.1,out.inside q hit.2⟩
    stackPoint := by rw [input];exact fun q hit => h.away q ⟨hit.1,gen.inside q hit.2⟩
    stackScalar := by rw [scalar];exact fun q hit => h.away q ⟨hit.1,sc.inside q hit.2⟩
    outputLink := by rw [output];exact fun q hit => h.linkFar q ⟨out.inside q hit.1,hit.2⟩
    outputPoint := by rw [output,input];exact fun q hit => ready.separate (a := 524784) (al := 144) (b := 524928) (bl := 144) (by decide) (by have := ready.space;omega) q hit.symm
    outputScalar := by rw [output,scalar];exact fun q hit => ready.separate (a := 524320) (al := 32) (b := 524928) (bl := 144) (by decide) (by have := ready.space;omega) q hit.symm
    stackRead := g.stackRead
    stackWrite := g.stackWrite
    readLink := g.readLink
    readPoint := g.readPoint
    readScalar := g.readScalar
    writeOutput := g.writeOutput
    alignedSP := g.alignedSP
    alignedOutput := by rw [z];exact out.aligned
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

#print axioms Site.child
end Scalar

namespace ADX
open Crypto.BlsG1Mul.Standard.X86_64.ADX
open Crypto.Kzg.VerifyImpl.X86_64.Stages.ADX (MulPSite)

structure Site (ctx : Context) (r : Region) (s : Cpu) : Prop where
  pc : s.rip = target ctx
  ret : s.mem.readSize .q (PointArgs.sp s) = link ctx
  src : s.regs.get .rdi = (tmp r).base
  exp : s.regs.get .rsi = (Differences.scalar r).base
  dst : s.regs.get .rdx = (multiple r).base
  access : MulPSite (target ctx) ctx.auth s
  extent : (stackAndLink s).Valid
  away : (callerOwned s).Disjoint r
  linkFar : r.Disjoint (entryLink s)
  live : s.ms = none

def Site.child (h : Site ctx r s) (ready : Ready r cap n)
    (generator : HasPoint (byteView s.mem) (tmp r) EthLib.Cryptography.Bls.G1.generator) :
    Crypto.BlsG1Mul.Standard.X86_64.ADX.Call (target ctx) := by
  have gen := ready.usable 524784 144 (by decide) (by have := ready.space;omega)
  have sc := ready.usable 524320 32 (by decide) (by have := ready.space;omega)
  have out := ready.usable 524928 144 (by decide) (by have := ready.space;omega)
  have point : BlsG1Neg.Valid (readPoint (byteView s.mem) (tmp r).base) ∧
      BlsG1Double.onCurve (decode (readPoint (byteView s.mem) (tmp r).base)) :=
    ⟨generator.canonical,by rw [generator.value];exact generator.curve⟩
  have x := h.src
  have y := h.exp
  have z := h.dst
  have g := h.access
  have input : pointInput s = pointRegion (tmp r).base := by unfold pointInput;rw [x]
  have scalar : scalarInput s = ⟨(Differences.scalar r).base,32⟩ := by unfold scalarInput;rw [y]
  have output : pointOutput s = pointRegion (multiple r).base := by unfold pointOutput;rw [z]
  exact {
    cpu := s
    authority := ctx.auth
    pc := h.pc
    live := h.live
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
    stackLinkValid := h.extent
    outputValid := by rw [output];exact out.valid
    pointValid := by rw [input];exact gen.valid
    scalarValid := by rw [scalar];exact sc.valid
    stackOutput := by rw [output];exact fun q hit => h.away q ⟨hit.1,out.inside q hit.2⟩
    stackPoint := by rw [input];exact fun q hit => h.away q ⟨hit.1,gen.inside q hit.2⟩
    stackScalar := by rw [scalar];exact fun q hit => h.away q ⟨hit.1,sc.inside q hit.2⟩
    outputLink := by rw [output];exact fun q hit => h.linkFar q ⟨out.inside q hit.1,hit.2⟩
    outputPoint := by rw [output,input];exact fun q hit => ready.separate (a := 524784) (al := 144) (b := 524928) (bl := 144) (by decide) (by have := ready.space;omega) q hit.symm
    outputScalar := by rw [output,scalar];exact fun q hit => ready.separate (a := 524320) (al := 32) (b := 524928) (bl := 144) (by decide) (by have := ready.space;omega) q hit.symm
    stackRead := g.stackRead
    stackWrite := g.stackWrite
    readLink := g.readLink
    readPoint := g.readPoint
    readScalar := g.readScalar
    writeOutput := g.writeOutput
    alignedSP := g.alignedSP
    alignedOutput := by rw [z];exact out.aligned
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

#print axioms Site.child
end ADX
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.GeneratorMul
