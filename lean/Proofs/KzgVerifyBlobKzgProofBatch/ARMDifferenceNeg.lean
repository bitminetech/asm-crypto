import Proofs.KzgVerifyImpl.ARMNegCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptLeg
import Proofs.KzgVerifyBlobKzgProofBatch.DifferenceStep

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Negate
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.KzgFrNeg.ARM64 (Invocation inputAddr resultAddr)
open Crypto.Kzg.VerifyImpl.ARM64
open Crypto.Kzg.VerifyImpl.ARM64.Stages (NegSite)

def call : Dispatch.Call := (872,"crypto_kzg_fr_neg",-8352)
def target (ctx : Context) := Dispatch.target ctx.profile call ctx.base
def link (ctx : Context) := Dispatch.link 4 call ctx.base
def out (s : State) := Crypto.KzgFrNeg.ARM64.run s

structure Site (ctx : Context) (r : Region) (n i : Nat) (s : State) : Prop where
  pc : s.pc = target ctx
  ret : s.readReg64 .lr = link ctx
  src : inputAddr s = (Column.ys.cell r n i).base
  dst : resultAddr s = (neg r).base
  access : NegSite (target ctx) s
  live : s.status = .Running

variable {ctx : Context} {v : Input} {r : Region} {a : Batch} {i : Nat} {s t : State} {row : Values}

def Site.child (h : Site ctx r v.blobs.size i s) (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r s.mem a i row) : Invocation (target ctx) := by
  have src := h.src
  have dst := h.dst
  have g := h.access
  have input := Column.usable ready before.lt .ys
  have output := ready.usable 524784 32 (by decide) (by have := ready.space;omega)
  have value := before.operands.2.range
  exact {
    cpu := s
    pc := h.pc
    live := h.live
    code := g.code
    codeExtent := g.codeExtent
    constantsExtent := g.constantsExtent
    constantsMatch := g.constantsMatch
    valid := by rw [src];exact value
    resultExtent := by rw [dst];exact output.valid
    inputExtent := by rw [src];exact input.valid
    codeDisjoint := g.codeDisjoint
    constantsDisjoint := g.constantsDisjoint
    alignedResult := by rw [dst];exact output.aligned
    alignedInput := by rw [src];exact input.aligned
    alignedStack := g.alignedStack
    alignedReturn := g.alignedReturn
    readInput := g.readInput
    readConstants := g.readConstants
    writeResult := g.writeResult
    inputDisjoint := by rw [dst,src];exact Column.early ready before.lt .ys (by decide) }

theorem Site.completed (h : Site ctx r v.blobs.size i s) (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r s.mem a i row) :
    (out s).pc = link ctx ∧ (out s).sp = s.sp ∧
    Differences.Current v r (out s).mem a i row ∧
    VerifyImpl.ScalarAt (out s).mem (neg r).base (-row.y) := by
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Negate
