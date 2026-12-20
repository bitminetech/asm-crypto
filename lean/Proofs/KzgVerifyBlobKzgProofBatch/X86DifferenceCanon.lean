import Proofs.KzgVerifyImpl.X86CanonResult
import Proofs.KzgVerifyBlobKzgProofBatch.X86DifferenceNegPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Canonical
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.Kzg.FrCanonical.X86_64 (Invocation inputRegion outputRegion wideStack ownedStack)
open Crypto.Kzg.VerifyImpl.X86_64.Stages (CanonSite)
open Crypto.Kzg.G1Fft.X86_64.Session.Canonical (Serial Route cost)

def call : Dispatch.Call := (1064,"crypto_kzg_fr_canonical",-9280)
def target (ctx : Context) := Dispatch.target ctx.profile call ctx.base
def link (ctx : Context) := Dispatch.link 5 call ctx.base

structure Site (ctx : Context) (r : Region) (s : Cpu) : Prop where
  pc : s.rip = target ctx
  ret : s.mem.readSize .q (PointArgs.sp s) = link ctx
  src : inputRegion s = neg r
  dst : outputRegion s = scalar r
  access : CanonSite (target ctx) ctx.auth s
  extent : (wideStack s).Valid
  far : (wideStack s).Disjoint r
  live : s.ms = none

variable {ctx : Context} {r : Region} {s t u : Cpu} {cap n : Nat} {e : Events}

def Site.child (h : Site ctx r s) (ready : Ready r cap n) : Invocation (target ctx) := by
  have src := h.src
  have dst := h.dst
  have g := h.access
  have input := ready.usable 524784 32 (by decide) (by have := ready.space;omega)
  have output := ready.usable 524320 32 (by decide) (by have := ready.space;omega)
  exact {
    cpu := s
    authority := ctx.auth
    pc := h.pc
    live := h.live
    code := g.code
    multiplyImage := g.multiplyImage
    stackAlign := g.stackAlign
    inputAlign := by rw [src];exact input.aligned
    outputAlign := by rw [dst];exact output.aligned
    constantsAlign := g.constantsAlign
    stackValid := h.extent
    codeValid := g.codeValid
    calleeValid := g.calleeValid
    inputValid := by rw [src];exact input.valid
    outputValid := by rw [dst];exact output.valid
    constantsValid := g.constantsValid
    outputInput := by rw [src,dst];exact ready.separate (a := 524320) (al := 32) (b := 524784) (bl := 32) (by decide) (by have := ready.space;omega)
    stackInput := by rw [src];exact fun q hit => h.far q ⟨hit.1,input.inside q hit.2⟩
    stackOutput := by rw [dst];exact fun q hit => h.far q ⟨hit.1,output.inside q hit.2⟩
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

theorem Site.pair (h : Site ctx r s) (g : Site ctx r t) (ready : Ready r cap n)
    (stack : PointArgs.sp s = PointArgs.sp t) :
    ∃ e u w, List.length e ≤ cost ∧ Serial (h.child ready) e u ∧ Serial (g.child ready) e w := by
  have inputs : Crypto.Kzg.FrCanonical.X86_64.SamePublic (h.child ready) (g.child ready) :=
    ⟨stack,congrArg Region.base (h.src.trans g.src.symm),congrArg Region.base (h.dst.trans g.dst.symm),
      h.ret.trans g.ret.symm⟩
  obtain ⟨u,e,x⟩ := Crypto.Kzg.G1Fft.X86_64.Session.Canonical.run (h.child ready)
  obtain ⟨w,f,y⟩ := Crypto.Kzg.G1Fft.X86_64.Session.Canonical.run (g.child ready)
  have same := Route.public inputs x.path y.path
  subst f
  exact ⟨e,u,w,x.path.length,x,y⟩

#print axioms Site.child
#print axioms Site.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Canonical
