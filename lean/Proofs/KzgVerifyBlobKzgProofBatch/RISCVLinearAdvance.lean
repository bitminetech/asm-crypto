import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearReset

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open LinearArgs (ops offset call Layout launch written)
open Weights (Header Frame Inputs Output)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom request instructionBound)

open Weights (Before After phase)

structure Setup (ctx : Context) (rom : Rom) (p : Bool) (v : Input) (r : Region)
    (a : Batch) (s : CPU) where
  site : Site ctx rom (phase p) r v.blobs.size s
  next : ∀ {trace u}, Run ctx rom (phase p) r v.blobs.size a s trace u → Continue ctx r p u

structure Segment where
  call : Trace
  tail : Events

def Segment.steps (tr : Segment) := tr.call.steps + tr.tail.length

inductive Advance (ctx : Context) (rom : Rom) (p : Bool) (v : Input) (r : Region)
    (a : Batch) (s : CPU) : Segment → CPU → Prop where
  | mk {trace u} (run : Run ctx rom (phase p) r v.blobs.size a s trace u)
      (next : Continue ctx r p u) :
    Advance ctx rom p v r a s ⟨trace,resetLog p u⟩ (resume p u)

variable {ctx : Context} {rom : Rom} {p : Bool} {v : Input} {r : Region} {a : Batch}
    {s t u : CPU}

theorem Advance.result {log : Segment} (h : Advance ctx rom p v r a s log u)
    (ready : Ready r v.capacity v.blobs.size) (before : Before p v r s.mem a) :
    After p v r u.mem a ∧ u.pc = ctx.base + BitVec.ofNat 64 (atLoop p) ∧
    u.reg 2 = s.reg 2 ∧ log.steps ≤ 24 + instructionBound v.blobs.size := by
  cases h with
  | @mk trace mid run next =>
    obtain ⟨out,frame,pc,sp,cost⟩ := run.result ready
    obtain ⟨_,pos,stk,keep⟩ := next.run pc
    refine ⟨(before.result ready out frame).keep ready keep,pos,stk.trans sp,?_⟩
    change trace.steps + (resetLog p mid).length ≤ _
    have := reset_length p mid
    omega

theorem Setup.pair (h : Setup ctx rom p v r a s) (g : Setup ctx rom p v r a t)
    (ready : Ready r v.capacity v.blobs.size) (stack : s.reg 2 = t.reg 2)
    (left : Before p v r s.mem a) (right : Before p v r t.mem a) :
    ∃ log u z, Advance ctx rom p v r a s log u ∧ Advance ctx rom p v r a t log z := by
  obtain ⟨lh,lf⟩ := h.site.prepare ready
  obtain ⟨rh,rf⟩ := g.site.prepare ready
  obtain ⟨log,u,z,one,two⟩ := h.site.pair g.site ready stack
    (left.inputs ready lh lf) (right.inputs ready rh rf)
  obtain ⟨_,_,pc,sp,_⟩ := one.result ready
  obtain ⟨_,_,pc',sp',_⟩ := two.result ready
  have eq := reset_trace p u z (pc.trans pc'.symm) (sp.trans (stack.trans sp'.symm))
  refine ⟨_,_,resume p z,.mk one (h.next one),?_⟩
  rw [eq]
  exact .mk two (g.next two)

#print axioms Advance.result
#print axioms Setup.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage
