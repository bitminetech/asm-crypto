import Proofs.KzgVerifyBlobKzgProofBatch.X86ValidationRowLimit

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

variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : Cpu}
    {row : RowTrace} {check : Check} {trace : Trace} {k : Option Check}

theorem Turn.bound (turn : Turn ctx v w i s row u check) :
    rowSteps row ≤ rowLimit ctx.adx := bodyBound turn.body

theorem guardSize (s : Cpu) : (guardLog s).length ≤ 3 :=
  (by decide : 3 ≤ 3)

theorem jumpSize (s : Cpu) : (jumpLog s).length ≤ 2 :=
  (by decide : 2 ≤ 2)

theorem rejectSize (check : Check) (s : Cpu) : (Reject.log check s).length ≤ 17 := by
  cases check
  · exact (by decide : 11 ≤ 17)
  · exact (by decide : 10 ≤ 17)
  · exact (by decide : 11 ≤ 17)

noncomputable def limit (ctx : Context) (_w : Buffers) (n : Nat) :=
  n * (rowLimit ctx.adx + 20) + 3

theorem Run.bound (run : Run ctx v w i s trace t k) :
    trace.steps ≤ limit ctx w (v.blobs.size - i) := by
  unfold limit
  induction run with
  | @stop i s done guard =>
    rw [Trace.steps, Nat.sub_eq_zero_of_le done, Nat.zero_mul, Nat.zero_add]
    exact guardSize s
  | @fail i s row u check turn bad exit =>
    have n : v.blobs.size - i = (v.blobs.size - (i+1)) + 1 := by have := turn.lt; omega
    rw [Trace.steps, n, Nat.succ_mul]
    have := guardSize s
    have := turn.bound
    have := rejectSize check u
    omega
  | @more i s row u tail t k turn ok gate jump valid free rest ih =>
    have n : v.blobs.size - i = (v.blobs.size - (i+1)) + 1 := by have := turn.lt; omega
    rw [Trace.steps, n, Nat.succ_mul]
    have := guardSize s
    have := turn.bound
    have := gateBound .proof ctx.base u
    have := jumpSize (next .proof ctx.base u)
    omega

theorem Run.fromZero (run : Run ctx v w 0 s trace t k) :
    trace.steps ≤ limit ctx w v.blobs.size := by
  simpa only [Nat.sub_zero] using run.bound

#print axioms Turn.bound
#print axioms guardSize
#print axioms jumpSize
#print axioms rejectSize
#print axioms Run.bound
#print axioms Run.fromZero
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
