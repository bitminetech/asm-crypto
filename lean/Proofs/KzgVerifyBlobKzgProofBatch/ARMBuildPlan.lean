import Proofs.KzgVerifyBlobKzgProofBatch.ARMTwistPlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketBuild
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Differences (pairs addr)
open Crypto.Kzg.BatchImages.Workspace (slot)

structure AccessPlan (ctx : Context) (l : Caller.Layout) (v : Input) (s : State) : Prop where
  first : PacketCount.Access ctx s
  points : ∀ {m}, ∀ h : PacketCount.Setup ctx (l.scratch v) s, CopiedTo h m →
    PacketPoints.AccessPlan ctx l v m
  twist : ∀ {m e u}, ∀ h : PacketCount.Setup ctx (l.scratch v) s, CopiedTo h m →
    PacketPoints.Run ctx v (l.scratch v) l.settings l.valid m e u → PacketTwist.AccessPlan ctx (l.scratch v) u

theorem copiedPC (h : PacketCount.Setup ctx (l.scratch v) s) (eq : CopiedTo h t) :
    t.pc = ctx.base + BitVec.ofNat 64 (Transport.stop .proofs) := by
  cases eq
  exact h.copy.result.1

def AccessPlan.setup (g : AccessPlan ctx l v s)
    (d : Tail.Base l v caller s) (valid : (l.buffers v).Valid v) (space : Caller.Space l v (frame caller))
    (data : Caller.Contents l v s.mem)
    (pos : s.pc = LinearStage.link ctx .differences) (live : s.status = .Running) :
    Setup ctx v (l.scratch v) l.settings l.valid s := by
  let h := g.first.setup d pos live
  refine ⟨h,?_,?_⟩
  · intro m moved
    obtain ⟨now,eff,alive⟩ := h.frameState moved d valid space
    exact (g.points h moved).setup now space (eff.inputs space data)
      (copiedPC h moved) alive
  · intro m e u moved run
    have now := (h.frameState moved d valid space).1
    obtain ⟨cur,_,next,alive⟩ := run.frameState now valid space
    exact (g.twist h moved run).setup cur next alive

theorem Run.frameState {tr : Trace} (run : Run ctx v (l.scratch v) l.settings l.valid s tr t)
    (d : Tail.Base l v caller s) (valid : (l.buffers v).Valid v) (space : Caller.Space l v (frame caller)) :
    Tail.Packet l v caller t ∧ Caller.Effect l v (frame caller) s.mem t.mem ∧
    t.pc = ctx.base + 1408#64 ∧ t.status = .Running := by
  cases run with
  | mk copy moved points twist finish =>
    obtain ⟨now,first,_⟩ := copy.frameState moved d valid space
    obtain ⟨cur,mid,_⟩ := points.frameState now valid space
    obtain ⟨last,eff,done⟩ := twist.frameState finish cur valid space
    exact ⟨last,(first.trans mid).trans eff,done⟩

#print axioms copiedPC
#print axioms AccessPlan.setup
#print axioms Run.frameState
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketBuild
