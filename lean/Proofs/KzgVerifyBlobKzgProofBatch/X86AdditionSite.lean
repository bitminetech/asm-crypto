import Proofs.KzgVerifyImpl.X86ScalarAddPResult
import Proofs.KzgVerifyImpl.X86ADXAddPResult
import Proofs.KzgVerifyBlobKzgProofBatch.Addition
import Proofs.KzgVerifyBlobKzgProofBatch.X86GeneratorPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointAdd
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Addition (Inputs left right result)
open Crypto.BlsG1Double (pointRegion readPoint pointValue)
open Crypto.X86_64.Linked (LinkedReplay)

def call (p : Bool) : Dispatch.Call := (if p then 1778 else 1374,"crypto_bls_g1_add",-59088)
def target (ctx : Context) (p : Bool) := Dispatch.target ctx.profile (call p) ctx.base
def link (ctx : Context) (p : Bool) := Dispatch.link 5 (call p) ctx.base

structure Effect (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s t : Cpu) : Prop where
  pc : t.rip = link ctx p
  sp : PointArgs.sp t = PointArgs.sp s + 8#64
  frame : ∀ q, r.Contains q → ¬(result r n i p).Contains q → (byteView t.mem).cells q = (byteView s.mem).cells q
  value : pointValue (byteView t.mem) (result r n i p).base =
    BlsG1Add.reference (readPoint (byteView s.mem) (left r n i p).base) (readPoint (byteView s.mem) (right r p).base)
  outside : ∀ q, ¬(Crypto.HMACSHA256.stackRegion (s.regs.get .rsp) 1384).Contains q →
    ¬(result r n i p).Contains q → (Crypto.X86_64.byteView t.mem).cells q = (Crypto.X86_64.byteView s.mem).cells q
  saved : t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .r13 = s.regs.get .r13
  live : t.ms = none

variable {ctx : Context} {r : Region} {i n cap : Nat} {p : Bool} {s t : Cpu}
    {u v : Point}

namespace Scalar
open Crypto.Kzg.VerifyImpl.X86_64.Stages.Scalar (AddPSite)

structure Site (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : Cpu) : Prop where
  pc : s.rip = target ctx p
  ret : s.mem.readSize .q (PointArgs.sp s) = link ctx p
  src : (Crypto.BlsG1Add.X86_64.layout s).first = (left r n i p).base
  arg : (Crypto.BlsG1Add.X86_64.layout s).second = (right r p).base
  dst : (Crypto.BlsG1Add.X86_64.layout s).destination = (result r n i p).base
  access : AddPSite (target ctx p) ctx.auth s
  extent : (Crypto.BlsG1Add.Standard.X86_64.stackRegion s).Valid
  away : (Crypto.BlsG1Add.Standard.X86_64.stackRegion s).Disjoint r
  linkValid : (Crypto.BlsG1Add.Standard.X86_64.linkRegion s).Valid
  linkFar : r.Disjoint (Crypto.BlsG1Add.Standard.X86_64.linkRegion s)
  stackLink : (Crypto.BlsG1Add.Standard.X86_64.stackRegion s).Disjoint (Crypto.BlsG1Add.Standard.X86_64.linkRegion s)
  live : s.ms = none

def Site.child (h : Site ctx r n i p s) (ready : Ready r cap n)
    (points : Inputs r n i p (byteView s.mem) u v) :
    Crypto.BlsG1Add.Standard.X86_64.Ambient.Call (target ctx p) := by
  have facts := points.space (d := Crypto.BlsG1Add.X86_64.layout s) ready h.away h.src h.arg h.dst
  have g := h.access
  exact {
    cpu := s
    authority := ctx.auth
    pc := h.pc
    live := h.live
    code := g.code
    codeExtent := g.codeExtent
    codeExecutable := g.codeExecutable
    sourceValid := facts.sourceValid
    outputValid := by rw [h.dst];exact facts.out.valid
    stackValid := h.extent
    poolValid := g.poolValid
    oneValid := g.oneValid
    linkValid := h.linkValid
    stackSource := facts.stackSource
    stackOutput := by rw [h.dst];exact fun q hit => h.away q ⟨hit.1,facts.out.inside q hit.2⟩
    stackLink := h.stackLink
    stackPool := g.stackPool
    stackOne := g.stackOne
    stackCode := g.stackCode
    outLink := by rw [h.dst];exact fun q hit => h.linkFar q ⟨facts.out.inside q hit.1,hit.2⟩
    outPool := g.outPool
    outOne := g.outOne
    outCode := g.outCode
    disjoint := facts.disjoint
    readSource := g.readSource
    readStack := g.readStack
    readPool := g.readPool
    readOne := g.readOne
    readLink := g.readLink
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    alignedSource := facts.aligned
    alignedOutput := by rw [h.dst];exact facts.out.aligned
    alignedStack := g.alignedStack
    returnCanonical := g.returnCanonical
    calleeCanonical := g.calleeCanonical
    resumeCanonical := g.resumeCanonical
    canonicalInput := facts.canonical
    oneMatches := g.oneMatches
    doubleCanonical := g.doubleCanonical
    selectorCanonical := g.selectorCanonical
    doubleResume := g.doubleResume
    selectorResume := g.selectorResume
    modulusMatches := g.modulusMatches
    inverseMatches := g.inverseMatches
    curveFirst := facts.curves.1
    curveSecond := facts.curves.2 }

#print axioms Site.child
end Scalar

namespace ADX
open Crypto.Kzg.VerifyImpl.X86_64.Stages.ADX (AddPSite)

structure Site (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : Cpu) : Prop where
  pc : s.rip = target ctx p
  ret : s.mem.readSize .q (PointArgs.sp s) = link ctx p
  src : (Crypto.BlsG1Add.X86_64.layout s).first = (left r n i p).base
  arg : (Crypto.BlsG1Add.X86_64.layout s).second = (right r p).base
  dst : (Crypto.BlsG1Add.X86_64.layout s).destination = (result r n i p).base
  access : AddPSite (target ctx p) ctx.auth s
  extent : (Crypto.BlsG1Add.Standard.X86_64.ADX.stackRegion s).Valid
  away : (Crypto.BlsG1Add.Standard.X86_64.ADX.stackRegion s).Disjoint r
  linkValid : (Crypto.BlsG1Add.Standard.X86_64.ADX.linkRegion s).Valid
  linkFar : r.Disjoint (Crypto.BlsG1Add.Standard.X86_64.ADX.linkRegion s)
  stackLink : (Crypto.BlsG1Add.Standard.X86_64.ADX.stackRegion s).Disjoint (Crypto.BlsG1Add.Standard.X86_64.ADX.linkRegion s)
  live : s.ms = none

def Site.child (h : Site ctx r n i p s) (ready : Ready r cap n)
    (points : Inputs r n i p (byteView s.mem) u v) :
    Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Call (target ctx p) := by
  have facts := points.space (d := Crypto.BlsG1Add.X86_64.layout s) ready h.away h.src h.arg h.dst
  have g := h.access
  exact {
    cpu := s
    authority := ctx.auth
    pc := h.pc
    live := h.live
    code := g.code
    codeExtent := g.codeExtent
    codeExecutable := g.codeExecutable
    sourceValid := facts.sourceValid
    outputValid := by rw [h.dst];exact facts.out.valid
    stackValid := h.extent
    poolValid := g.poolValid
    oneValid := g.oneValid
    linkValid := h.linkValid
    stackSource := facts.stackSource
    stackOutput := by rw [h.dst];exact fun q hit => h.away q ⟨hit.1,facts.out.inside q hit.2⟩
    stackLink := h.stackLink
    stackPool := g.stackPool
    stackOne := g.stackOne
    stackCode := g.stackCode
    outLink := by rw [h.dst];exact fun q hit => h.linkFar q ⟨facts.out.inside q hit.1,hit.2⟩
    outPool := g.outPool
    outOne := g.outOne
    outCode := g.outCode
    disjoint := facts.disjoint
    readSource := g.readSource
    readStack := g.readStack
    readPool := g.readPool
    readOne := g.readOne
    readLink := g.readLink
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    alignedSource := facts.aligned
    alignedOutput := by rw [h.dst];exact facts.out.aligned
    alignedStack := g.alignedStack
    returnCanonical := g.returnCanonical
    calleeCanonical := g.calleeCanonical
    resumeCanonical := g.resumeCanonical
    canonicalInput := facts.canonical
    oneMatches := g.oneMatches
    doubleCanonical := g.doubleCanonical
    selectorCanonical := g.selectorCanonical
    doubleResume := g.doubleResume
    selectorResume := g.selectorResume
    modulusMatches := g.modulusMatches
    inverseMatches := g.inverseMatches
    curveFirst := facts.curves.1
    curveSecond := facts.curves.2 }

#print axioms Site.child
end ADX
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointAdd
