import Proofs.KzgVerifyImpl.ARMCanonResult
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceNegPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Canonical
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.Kzg.FrCanonical.ARM64 (Invocation inputRegion outputRegion stackRegion)
open Crypto.Kzg.VerifyImpl.ARM64.Stages (CanonSite)
open Crypto.Kzg.G1Fft.ARM64.Session.Canonical (Serial Route cost)

def call : Dispatch.Call := (884,"crypto_kzg_fr_canonical",-7536)
def target (ctx : Context) := Dispatch.target ctx.profile call ctx.base
def link (ctx : Context) := Dispatch.link 4 call ctx.base

structure Site (ctx : Context) (r : Region) (s : State) : Prop where
  pc : s.pc = target ctx
  ret : s.readReg64 .lr = link ctx
  src : inputRegion s = neg r
  dst : outputRegion s = scalar r
  access : CanonSite (target ctx) s
  extent : (stackRegion s).Valid
  far : (stackRegion s).Disjoint r
  live : s.status = .Running

variable {ctx : Context} {r : Region} {s t u : State} {cap n : Nat} {e : Events}

def Site.child (h : Site ctx r s) (ready : Ready r cap n) : Invocation (target ctx) := by
  have src := h.src
  have dst := h.dst
  have g := h.access
  have input := ready.usable 524784 32 (by decide) (by have := ready.space;omega)
  have output := ready.usable 524320 32 (by decide) (by have := ready.space;omega)
  exact {
    cpu := s
    live := h.live
    pc := h.pc
    image := g.image
    multiplyImage := g.multiplyImage
    stackAligned := g.stackAligned
    savedAligned := g.savedAligned
    localAligned := g.localAligned
    returnAligned := g.returnAligned
    inputAligned := by rw [src];exact input.aligned
    outputAligned := by rw [dst];exact output.aligned
    constantAligned := g.constantAligned
    codeValid := g.codeValid
    stackValid := h.extent
    inputValid := by rw [src];exact input.valid
    outputValid := by rw [dst];exact output.valid
    multiplyValid := g.multiplyValid
    constantsValid := g.constantsValid
    outputInput := by rw [src,dst];exact ready.separate (a := 524320) (al := 32) (b := 524784) (bl := 32) (by decide) (by have := ready.space;omega)
    stackInput := by rw [src];exact fun q hit => h.far q ⟨hit.1,input.inside q hit.2⟩
    stackOutput := by rw [dst];exact fun q hit => h.far q ⟨hit.1,output.inside q hit.2⟩
    stackCode := g.stackCode
    stackMultiply := g.stackMultiply
    stackConstants := g.stackConstants
    outputCode := g.outputCode
    outputMultiply := g.outputMultiply
    outputConstants := g.outputConstants
    readInput := g.readInput
    readConstants := g.readConstants
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    constantsMatch := g.constantsMatch
    inverseMatch := g.inverseMatch }

theorem Site.pair (h : Site ctx r s) (g : Site ctx r t) (ready : Ready r cap n)
    (stack : s.sp = t.sp) :
    ∃ e u w, List.length e ≤ cost ∧ Serial (h.child ready) e u ∧ Serial (g.child ready) e w := by
  have inputs : Crypto.Kzg.FrCanonical.ARM64.SamePublic (h.child ready) (g.child ready) :=
    ⟨stack,congrArg Region.base (h.src.trans g.src.symm),congrArg Region.base (h.dst.trans g.dst.symm),
      h.ret.trans g.ret.symm⟩
  obtain ⟨u,e,x⟩ := Crypto.Kzg.G1Fft.ARM64.Session.Canonical.run (h.child ready)
  obtain ⟨w,f,y⟩ := Crypto.Kzg.G1Fft.ARM64.Session.Canonical.run (g.child ready)
  have same := Route.public inputs x.path y.path
  subst f
  exact ⟨e,u,w,x.path.length,x,y⟩

#print axioms Site.child
#print axioms Site.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Canonical
