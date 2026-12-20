import Proofs.KzgVerifyImpl.X86NegCall
import Proofs.KzgVerifyBlobKzgProofBatch.X86TranscriptLeg
import Proofs.KzgVerifyBlobKzgProofBatch.DifferenceStep

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Negate
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.KzgFrNeg.X86_64 (Invocation inputAddr resultAddr stackAddr stackRegion)
open Crypto.Kzg.VerifyImpl.X86_64
open Crypto.Kzg.VerifyImpl.X86_64.Stages (NegSite)

def call : Dispatch.Call := (1045,"crypto_kzg_fr_neg",-10112)
def target (ctx : Context) := Dispatch.target ctx.profile call ctx.base
def link (ctx : Context) := Dispatch.link 5 call ctx.base
def out (s : Cpu) := Crypto.KzgFrNeg.X86_64.run s

structure Site (ctx : Context) (r : Region) (n i : Nat) (s : Cpu) : Prop where
  pc : s.rip = target ctx
  ret : s.mem.readSize .q (stackAddr s) = link ctx
  src : inputAddr s = (Column.ys.cell r n i).base
  dst : resultAddr s = (neg r).base
  access : NegSite (target ctx) ctx.auth s
  live : s.ms = none
  extent : (stackRegion s).Valid
  far : r.Disjoint (stackRegion s)

variable {ctx : Context} {v : Input} {r : Region} {a : Batch} {i : Nat} {s t : Cpu} {row : Values}

def Site.child (h : Site ctx r v.blobs.size i s) (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r (byteView s.mem) a i row) : Invocation (target ctx) := by
  have src := h.src
  have dst := h.dst
  have g := h.access
  have input := Column.usable ready before.lt .ys
  have output := ready.usable 524784 32 (by decide) (by have := ready.space;omega)
  have value := before.operands.2.range
  exact {
    cpu := s
    authority := ctx.auth
    pc := h.pc
    code := g.code
    live := h.live
    stackAligned := g.stackAligned
    resultAligned := by rw [dst];exact output.aligned
    inputAligned := by rw [src];exact input.aligned
    returnCanonical := g.returnCanonical
    codeExtent := g.codeExtent
    constantExtent := g.constantExtent
    constantMatch := g.constantMatch
    valid := by rw [Neg.words,src];exact value
    linkExtent := h.extent
    resultExtent := by rw [dst];exact output.valid
    inputExtent := by rw [src];exact input.valid
    separatesCode := g.separatesCode
    separatesConstant := g.separatesConstant
    separatesLink := by rw [dst];exact fun q hit => h.far q ⟨output.inside q hit.1,hit.2⟩
    codeAccess := g.codeAccess
    constantAccess := g.constantAccess
    linkAccess := g.linkAccess
    inputAccess := g.inputAccess
    writable := g.writable
    separatesInput := by rw [dst,src];exact Column.early ready before.lt .ys (by decide)
    executableReadOnly := g.executableReadOnly }

theorem Site.completed (h : Site ctx r v.blobs.size i s) (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r (byteView s.mem) a i row) :
    (out s).rip = link ctx ∧ PointArgs.sp (out s) = PointArgs.sp s + 8#64 ∧
    Differences.Current v r (byteView (out s).mem) a i row ∧
    VerifyImpl.ScalarAt (byteView (out s).mem) (neg r).base (-row.y) := by
  let c := h.child ready before
  have eq : c.cpu = s := rfl
  have eff := Neg.completed c
  rw [eq] at eff
  obtain ⟨m,pc,sp,_⟩ := eff
  rw [h.src,h.dst] at m
  exact ⟨pc.trans h.ret,
    sp,before.negated ready m⟩

#print axioms Site.child
#print axioms Site.completed
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Negate
