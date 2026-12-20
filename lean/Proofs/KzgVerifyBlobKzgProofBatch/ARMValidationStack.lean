import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationReach

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)



open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open Dispatch (target)
open Calculate (call launch)
open Crypto.Kzg.Challenge.ARM64 (address)
variable {img : Challenge.ARM64.Image} {l : Layout} {proofs : Region} {p : Placement}
  {base k : Address} {b : Blob} {c proof : Bytes48}  {s u : State} {es : RowTrace} {which : Check}

theorem pointStack {r : PointRow} {args body}
    (run : Validate.Stage r p base s args body u) :
    u.sp = s.sp := by
  cases run with
  | call _ path => exact path.sp

theorem parseStack {r : BlobRow} {args body}
    (run : Parse.Stage r p base s args body u) :
    u.sp = s.sp := by
  exact run.parser.abi.stack.trans run.start.enter.2.2.1

theorem gateStack (which : Check) (base : Address) (s : State) :
    (next which base s).sp = s.sp := by
  cases which <;> rfl

theorem bodyStack (h : Body img l proofs p base k b c proof s es u which)
    (stack : s.sp = k) : u.sp = k := by
  cases h with
  | commitment run _ _ => exact (pointStack run).trans stack
  | parse start _ run _ _ =>
    exact (parseStack run).trans ((gateStack _ _ _).trans ((pointStack start.point).trans stack))
  | proofPoint prep _ evaluationRun run _ =>
    exact (pointStack run).trans (evaluationRun.result.stack.trans prep.eval.stack_eq)

variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {entry : State}

theorem Turn.stack (h : Turn ctx v w i s es u which)
    (stack : s.sp = ctx.stack) : u.sp = ctx.stack :=
  bodyStack h.body (h.guard.state.2.1.trans stack)

theorem Reached.stack (h : Reached ctx v w entry i s)
    (baseStack : entry.sp = ctx.stack) : s.sp = ctx.stack := by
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
