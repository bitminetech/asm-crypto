import Proofs.KzgVerifyBlobKzgProofBatch.X86ValidationPair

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


variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {entry other s t u z : Cpu}



def rowSteps (row : RowTrace) : Nat :=
  row.first.length + row.commitment.length + row.gate.length + row.parseArgs.length +
    row.parse.length + row.parsed.length + row.challengeArgs.length + row.challenge.length +
    row.evalArgs.length + row.evaluation.length + row.last.length + row.proof.length

def Trace.steps : Trace → Nat
  | .stop guard => guard.length
  | .fail guard row exit => guard.length + rowSteps row + exit.length
  | .more guard row gate jump rest =>
    guard.length + rowSteps row + gate.length + jump.length + rest.steps

theorem Support.exit_stack (h : Support ctx v w entry)
    (past : Reached ctx v w entry i s) {trace : Trace} {k : Option Check}
    (run : Run ctx v w i s trace u k) (normal : k = none) :
    u.regs.get .rsp = ctx.stack + 8#64 := by
  induction run with
  | stop _ guard => exact guard.state.2.1.trans (h.stack past)
  | fail => cases normal
  | more turn ok _ _ _ _ _ ih => exact ih (.step past turn ok (h.success past turn ok)) normal

theorem Support.same_stack (h : Support ctx v w entry) (g : Support ctx v w other)
    {trace : Trace} (first : Run ctx v w 0 entry trace s none)
    (second : Run ctx v w 0 other trace t none) :
    s.regs.get .rsp = t.regs.get .rsp :=
  (h.exit_stack .first first rfl).trans (g.exit_stack .first second rfl).symm

#print axioms Support.exit_stack
#print axioms Support.same_stack
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
