import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationReach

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



open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open Dispatch (target)
open Calculate (call launch)

variable {img : Challenge.RISCV64.Image} {l : Layout} {proofs : Region} {p : Placement}
  {base k : Address} {b : Blob} {c proof : Bytes48}  {s u : CPU} {es : RowTrace} {which : Check}

theorem pointStack {r : PointRow} {args body}
    (run : Validate.Stage r p base s args body u) :
    u.reg 2 = s.reg 2 := by
  cases run with
  | call start valid actual site inc live path =>
    have eq := Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point.reg live.agree 2
    exact path.stack.trans (actual.enter.2.2.1.symm.trans (eq.trans start.enter.2.2.1))

theorem parseStack {r : BlobRow} {args body}
    (run : Parse.Stage r p base s args body u) :
    u.reg 2 = s.reg 2 := by
  exact run.parser.stack.trans run.start.enter.2.2.1

theorem gateStack (which : Check) (base : Address) (s : CPU) :
    (next which base s).reg 2 = s.reg 2 := by
  cases which <;> rfl

theorem bodyStack (h : Body img l proofs p base k b c proof s es u which)
    (stack : s.reg 2 = k) : u.reg 2 = k := by
  cases h with
  | commitment run _ _ => exact (pointStack run).trans stack
  | parse start _ run _ _ =>
    exact (parseStack run).trans ((gateStack _ _ _).trans ((pointStack start.point).trans stack))
  | proofPoint prep _ evaluationRun run _ =>
    exact (pointStack run).trans (evaluationRun.result.stack.trans prep.eval.stack_eq)

variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {entry : CPU}

theorem Turn.stack (h : Turn ctx v w i s es u which)
    (stack : s.reg 2 = ctx.stack) : u.reg 2 = ctx.stack :=
  bodyStack h.body (h.guard.state.2.1.trans stack)

theorem Reached.stack (h : Reached ctx v w entry i s)
    (baseStack : entry.reg 2 = ctx.stack) : s.reg 2 = ctx.stack := by
  induction h with
  | first => exact baseStack
  | step _ turn _ resume ih =>
    exact (resume.jump.state turn.lt).2.1.trans ((gateStack _ _ _).trans (turn.stack ih))

#print axioms pointStack
#print axioms parseStack
#print axioms gateStack
#print axioms bodyStack
#print axioms Turn.stack
#print axioms Reached.stack
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
