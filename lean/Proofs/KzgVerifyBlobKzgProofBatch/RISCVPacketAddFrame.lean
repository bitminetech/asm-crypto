import Proofs.KzgVerifyBlobKzgProofBatch.RISCVFlipFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Differences (pairs addr)
open Crypto.Kzg.BatchImages.Workspace (slot)

open PointSetup (Kind)
variable {kind : Kind} {tr : Trace}

theorem Front.packetStack (h : Front ctx (l.scratch v) v.blobs.size 0 .packet s) (d : Tail.Packet l v caller s) :
    h.cpu.reg 2 = (frame caller).child := by
  rw [h.stack,d.stack]
  simp [Crypto.BlsMillerLoop.Stack.child,frame]

def AddAt.packet (g : AddAt ctx true s)
    (d : Tail.Packet l v caller s) (space : Caller.Space l v (frame caller))
    (pos : s.pc = Flip.link ctx) :
    SumSetup ctx (l.scratch v) v.blobs.size 0 true s := by
  let h : Front ctx (l.scratch v) v.blobs.size 0 .packet s := by
    have b := g.args
    refine ⟨⟨(by simp),(by simp),(by simp),
      (by simp),fun _ => d.scratch,fun _ => d.packet,
      b.profile,pos,b.code,b.entry,b.read⟩,_,rfl⟩
  exact ⟨h,g.callee.available (h.packetStack d) space⟩

theorem SumRun.packet (run : SumRun ctx (l.scratch v) v.blobs.size 0 true s tr t)
    (d : Tail.Packet l v caller s) (valid : (l.buffers v).Valid v) (space : Caller.Space l v (frame caller)) :
    Tail.Packet l v caller t ∧ Caller.Effect l v (frame caller) s.mem t.mem ∧
    t.pc = PointAdd.link ctx true := by
  cases run with
  | mk h path effect bound =>
    have regs := h.registers.trans (savedHeld effect.saved)
    refine ⟨d.keep regs (h.restored effect.sp),?_,effect.pc⟩
    apply (h.effect).trans
    have ok := valid.ready.usable 525368 144 (by decide) (by have := valid.ready.space;omega)
    apply space.slot (depth := 1504) (by change 1504 ≤ 3904;decide) ok
    intro q stack _ miss
    apply effect.outside q _ miss
    rw [h.packetStack d]
    exact stack

#print axioms Front.packetStack
#print axioms AddAt.packet
#print axioms SumRun.packet
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront
