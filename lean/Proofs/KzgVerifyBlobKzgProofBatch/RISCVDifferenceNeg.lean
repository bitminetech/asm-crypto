import Proofs.KzgVerifyImpl.RISCVNegCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptLeg
import Proofs.KzgVerifyBlobKzgProofBatch.DifferenceStep

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Negate
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.KzgFrNeg.RISCV64 (Invocation inputAddr resultAddr)
open Crypto.Kzg.VerifyImpl.RISCV64
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (NegSite)

def call : Dispatch.Call := (846,"crypto_kzg_fr_neg",-8352)
def target (ctx : Context) := Dispatch.target ctx.profile call ctx.base
def link (ctx : Context) := Dispatch.link 4 call ctx.base
def out (s : CPU) := Crypto.KzgFrNeg.RISCV64.run s

structure Site (ctx : Context) (r : Region) (n i : Nat) (s : CPU) : Prop where
  pc : s.pc = target ctx
  ret : s.reg 1#5 = link ctx
  src : inputAddr s = (Column.ys.cell r n i).base
  dst : resultAddr s = (neg r).base
  access : NegSite (target ctx) s

variable {ctx : Context} {v : Input} {r : Region} {a : Batch} {i : Nat} {s t : CPU} {row : Values}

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
    code := g.code
    baseAligned := g.baseAligned
    stackAligned := g.stackAligned
    resultAligned := by rw [dst];exact output.aligned
    inputAligned := by rw [src];exact input.aligned
    returnAligned := g.returnAligned
    codeExtent := g.codeExtent
    constantExtent := g.constantExtent
    constantMatch := g.constantMatch
    valid := by rw [src];exact value
    resultExtent := by rw [dst];exact output.valid
    inputExtent := by rw [src];exact input.valid
    separateCode := g.separateCode
    separateConstant := g.separateConstant
    executable := g.executable
    writable := g.writable
    constantReadable := g.constantReadable
    inputReadable := g.inputReadable
    separateInput := by rw [dst,src];exact Column.early ready before.lt .ys (by decide) }

theorem Site.completed (h : Site ctx r v.blobs.size i s) (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r s.mem a i row) :
    (out s).pc = link ctx ∧ (out s).reg 2 = s.reg 2 ∧
    Differences.Current v r (out s).mem a i row ∧
    VerifyImpl.ScalarAt (out s).mem (neg r).base (-row.y) := by
  let c := h.child ready before
  have eq : c.cpu = s := rfl
  have eff := Neg.completed c
  rw [eq] at eff
  obtain ⟨m,pc,regs⟩ := eff
  rw [h.src,h.dst] at m
  exact ⟨pc.trans ((Crypto.HMACSHA256.RISCV64.aligned_link _ h.access.returnAligned).trans h.ret),
    regs 2#5 (by decide),before.negated ready m⟩

#print axioms Site.child
#print axioms Site.completed
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Negate
