import Proofs.KzgVerifyBlobKzgProofBatch.X86ValidationReach

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)



open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open Dispatch (target)
open Calculate (call launch)

variable {img : Challenge.X86_64.Image} {l : Layout} {proofs : Region} {p : Placement}
  {base k : Address} {b : Blob} {c proof : Bytes48} {adx : Bool} {auth : Authority} {s u : Cpu} {es : RowTrace} {which : Check}

theorem pointStack {r : PointRow} {args body}
    (run : Validate.Stage r p base adx auth s args body u) :
    u.regs.get .rsp = s.regs.get .rsp := by
  cases run with
  | call _ _ _ _ path => exact path.stack

theorem parseStack {r : BlobRow} {args body}
    (run : Parse.Stage r p base adx auth s args body u) :
    u.regs.get .rsp = s.regs.get .rsp := by
  have eq := run.start.enter.2.2.1
  exact run.parser.stack.trans ((congrArg (· + 8#64) eq).trans (BitVec.sub_add_cancel _ _))

theorem gateStack (which : Check) (base : Address) (s : Cpu) :
    (next which base s).regs.get .rsp = s.regs.get .rsp := by
  cases which <;> rfl

theorem bodyStack (h : Body img l proofs p base k b c proof adx auth s es u which)
    (stack : s.regs.get .rsp = k + 8#64) : u.regs.get .rsp = k + 8#64 := by
  cases h with
  | commitment run _ _ => exact (pointStack run).trans stack
  | parse start _ run _ _ =>
    exact (parseStack run).trans ((gateStack _ _ _).trans ((pointStack start.point).trans stack))
  | proofPoint prep _ evaluationRun run _ =>
    exact (pointStack run).trans (evaluationRun.result.stack.trans (congrArg (· + 8#64) prep.eval.stack_eq))

variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {entry : Cpu}

theorem Turn.stack (h : Turn ctx v w i s es u which)
    (stack : s.regs.get .rsp = ctx.stack + 8#64) : u.regs.get .rsp = ctx.stack + 8#64 :=
  bodyStack h.body (h.guard.state.2.1.trans stack)

theorem Reached.stack (h : Reached ctx v w entry i s)
    (baseStack : entry.regs.get .rsp = ctx.stack + 8#64) : s.regs.get .rsp = ctx.stack + 8#64 := by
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
