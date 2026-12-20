import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowEffect
import Proofs.KzgVerifyBlobKzgProofBatch.CallerUnpublished

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame)
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : CPU}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : CPU}

theorem jumpEffect (_jump : Back .validate ctx.profile ctx.base i v.blobs.size s) :
    Caller.Unpublished l v (frame entry) 112 s.mem (backState s).mem := by
  rw [backState,Loops.advance]
  exact Caller.Unpublished.refl _ _ _ _ _

theorem Run.effect (h : Run ctx v (l.buffers v) i s trace t k)
    (space : Caller.Space l v (frame entry)) (pointer : ctx.stack = (frame entry).child)
    (stack : s.reg 2 = ctx.stack) (pre : Rows v (l.scratch v) s.mem i a) :
    Caller.Unpublished l v (frame entry) 112 s.mem t.mem := by
  induction h generalizing a with
  | stop done guard =>
    rw [testState,guard.state.2.2.1]
    exact Caller.Unpublished.refl _ _ _ _ _
  | @fail i s trace u check turn bad exit =>
    obtain ⟨failure,raw⟩ := turn.failure pre bad
    have run := Reject.rejected_placed failure exit.profile ctx.base u exit.pc exit.code exit.entry raw exit.grants
    rw [run.2.2.2.2.1]
    exact (turn.effect space stack pointer).unpublished space (Initialize.split space.room)
  | @more i s row u tail t k turn ok gate jump rest ih =>
    obtain ⟨_,after⟩ := turn.advance pre ok gate jump
    have start := (turn.effect space stack pointer).unpublished space (Initialize.split space.room)
    have mid : (next .proof ctx.base u).reg 2 = ctx.stack :=
      (gateStack _ _ _).trans (turn.stack stack)
    have back := jumpEffect (entry := entry) (l := l) (ctx := ctx) (v := v) jump
    rw [(gate.run ok).2.2] at back
    exact (start.trans back).trans (ih ((jump.state turn.lt).2.1.trans mid) after)

#print axioms jumpEffect
#print axioms Run.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
