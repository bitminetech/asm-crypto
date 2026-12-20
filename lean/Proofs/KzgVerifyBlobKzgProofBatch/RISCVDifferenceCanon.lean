import Proofs.KzgVerifyImpl.RISCVCanonResult
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceNegPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Canonical
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.Kzg.FrCanonical.RISCV64 (Invocation inputRegion outputRegion stackRegion)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (CanonSite)
open Crypto.Kzg.G1Fft.RISCV64.Session.Canonical (Serial Route cost)

def call : Dispatch.Call := (856,"crypto_kzg_fr_canonical",-6832)
def target (ctx : Context) := Dispatch.target ctx.profile call ctx.base
def link (ctx : Context) := Dispatch.link 4 call ctx.base

structure Site (ctx : Context) (r : Region) (s : CPU) : Prop where
  pc : s.pc = target ctx
  ret : s.reg 1#5 = link ctx
  src : inputRegion s = neg r
  dst : outputRegion s = scalar r
  access : CanonSite (target ctx) s
  extent : (stackRegion s).Valid
  far : (stackRegion s).Disjoint r
  room : 224 ≤ (s.reg 2#5).toNat

variable {ctx : Context} {r : Region} {s t u : CPU} {cap n : Nat} {e : Events}

def Site.child (h : Site ctx r s) (ready : Ready r cap n) : Invocation (target ctx) := by
  have src := h.src
  have dst := h.dst
  have g := h.access
  have input := ready.usable 524784 32 (by decide) (by have := ready.space;omega)
  have output := ready.usable 524320 32 (by decide) (by have := ready.space;omega)
  exact {
    cpu := s
    pc := h.pc
    image := g.image
    fetchSuffix := g.fetchSuffix
    imageValid := g.imageValid
    executable := g.executable
    codeAlign := g.codeAlign
    multiplyAlign := g.multiplyAlign
    stackAlign := g.stackAlign
    returnAlign := g.returnAlign
    inputAlign := by rw [src];exact input.aligned
    outputAlign := by rw [dst];exact output.aligned
    constantAlign := g.constantAlign
    stackRoom := h.room
    stackValid := h.extent
    inputValid := by rw [src];exact input.valid
    outputValid := by rw [dst];exact output.valid
    constantValid := g.constantValid
    outputInput := by rw [src,dst];exact ready.separate (a := 524320) (al := 32) (b := 524784) (bl := 32) (by decide) (by have := ready.space;omega)
    stackInput := by rw [src];exact fun q hit => h.far q ⟨hit.1,input.inside q hit.2⟩
    stackOutput := by rw [dst];exact fun q hit => h.far q ⟨hit.1,output.inside q hit.2⟩
    scopeSeparated := g.scopeSeparated
    readInput := g.readInput
    readConstants := g.readConstants
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    constants := g.constants
    inverse := g.inverse }

theorem Site.pair (h : Site ctx r s) (g : Site ctx r t) (ready : Ready r cap n)
    (stack : s.reg 2 = t.reg 2) :
    ∃ e u w, List.length e ≤ cost ∧ Serial (h.child ready) e u ∧ Serial (g.child ready) e w := by
  have inputs : Crypto.Kzg.FrCanonical.RISCV64.SamePublic (h.child ready) (g.child ready) :=
    ⟨stack,congrArg Region.base (h.src.trans g.src.symm),congrArg Region.base (h.dst.trans g.dst.symm),
      h.ret.trans g.ret.symm⟩
  obtain ⟨u,e,x⟩ := Crypto.Kzg.G1Fft.RISCV64.Session.Canonical.run (h.child ready)
  obtain ⟨w,f,y⟩ := Crypto.Kzg.G1Fft.RISCV64.Session.Canonical.run (g.child ready)
  have same := Route.public inputs x.path y.path
  subst f
  exact ⟨e,u,w,x.path.length,x,y⟩

#print axioms Site.child
#print axioms Site.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Canonical
